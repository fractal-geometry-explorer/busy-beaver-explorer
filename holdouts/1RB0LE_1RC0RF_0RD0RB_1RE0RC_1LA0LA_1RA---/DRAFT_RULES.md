# Draft rule table: `1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Each cycle fills a gap of 0s four cells per sweep, and two passes then open a new gap about twice as long while rewriting a prefix of smaller gaps that grow by about 1.5 per cycle. Lean proves the fill sweeps; no halt in 28 cycles (1.06·10^17 steps) of a jumping simulator. Accelerated run: no halt in 2.15e5835 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 14 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^791 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20944 visits (from step 1789029). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 14 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 10`, `b = 0`, `c = 1`, `d = 0111`, `e = 0001110000`

Last tape (from the left): `c^2 b^3 c^3 b^5 c^3 0 c^3 b^3 c^3 d^3 e^2 0 c^3 b^133 c^3 b^14233 10 c^3 0 a^34640 c^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19976 | R C→C | N5 b, N1 a |  | x0 at N5 → x0 − 4; x1 at N1 → x1 + 4 | 64, 80, 96, … |
| 2 | 4 | R D→C | N1 b | at N0: `1` → `10 c^* 0 c^*` | x0 at N1 → x0 − 2; z0 → 3; z1 → 2 | 29 |
| 3 | 4 | R C→C | N4 b | at N0: `∅` → `a^*` | x0 at N4 → x0 − 4; z0 → 4 | 48 |
| 4 | 3 | R C→C | N1 a | at N5: `b^* 10` → `010` | x0 at N1 → x0 + 4 | 12288, 48976, 97856 |
| 5 | 2 | L E→E | N2 a | at N4: `1 b^* a^* b^* 1 b^* 1` → `a^* b^* a^* b^* c^*` | x0 at N2 → x0 − 1; z0 → 3; z1 → 4; z2 → 4; z3 → 2; z4 → 2 | 201 |
| 6 | 1 | R C→D | F3 b | at F5: `0 c^* b^* c^* d^* e^* b^* c^* 010 c^* 0 a^* c^*` → `b^* c^* 0 c^* 010 c^* 0 c^* b^* c^* 0 c^* b^* c^* b^* c^* b^* c^* b^* 1` | x0 at F3 → x0 − 2; z0 → 5; z1 → 3; z2 → 3; z3 → 5; z4 → 3; z5 → 7; z6 → 3; z7 → 3; z8 → 9; z9 → 3; z10 → 7; … | 13150 |
| 7 | 1 | L E→E | N2 a, M b, M a, F7 a, F5 a, F3 a, F1 a | at N4: `a^* b^* 1 b^* a^* b^* 1 b^* a^*` → `1 b^* a^* b^* 1 b^* 1` | x0 at N2 → x0 + 1; x1 at M → x1 + 1; x2 at M → x2 − 1; x3 at F7 → x3 + 9; x4 at F5 → x4 − 1; x5 at F3 → x5 + 4; x6 at F1 → x6 + 3057; z0 → 3; z1 → 3; z2 → 2; z3 → 5 | 18807859 |
| 8 | 1 | L E→E | N2 a, M a | at N4: `a^* b^* a^* b^* c^*` → `1 b^* a^* b^* 1 b^* 1 b^* 1` | x0 at N2 → x0 + 1; x1 at M → x1 + 1; z0 → 3; z1 → 2; z2 → 2; z3 → 3; z4 → 3 | 227 |
| 9 | 1 | R C→D | F3 b | at F5: `b^* c^* 0 c^* 010 c^* 0 c^* b^* c^* 0 c^* b^* c^* b^* c^* b^* c^* b^* 10 c^* 0 a^* c^*` → `0 c^* b^* c^* d^* b^* c^* b^* c^* b^* c^* b^* c^* b^* 1` | x0 at F3 → x0 + 2; z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 5; z5 → 3; z6 → 27; z7 → 3; z8 → 5; z9 → 3; z10 → 33; … | 25924 |
| 10 | 1 | L E→E | N2 a, F6 b, F5 a, F3 a, F1 a | at N4: `1 b^* a^* b^* 1 b^* 1 b^* 1 b^* a^* b^* a^*` → `a^* b^* 1 b^* a^* b^* 1 b^* 1` | x0 at N2 → x0 − 1; x1 at F6 → x1 + 1; x2 at F5 → x2 + 2; x3 at F3 → x3 + 28; x4 at F1 → x4 + 6110; z0 → 3; z1 → 2; z2 → 3; z3 → 2; z4 → 4; z5 → 3 | 75020745 |

**Phase level, side R.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R C→C | F3 b, M b, M b, N7 b, N5 b, N1 a | at F5: `b^* c^* 0 c^* 010 c^* 0 c^* b^* c^* 0` → `0 c^* b^* c^* d^* b^*` | x0 at F3 → x0 + 2; x1 at M → x1 + 18; x2 at M → x2 − 2; x3 at N7 → x3 + 8; x4 at N5 → x4 + 6118; x5 at N1 → x5 − 4; z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 5 | 18814289 |
| 2 | 1 | R C→C | F3 b, M b, N7 b, N5 b, N1 a | at F5: `0 c^* b^* c^* d^* b^*` → `b^* c^* 0 c^* 010 c^* 0` | x0 at F3 → x0 − 2; x1 at M → x1 − 22; x2 at N7 → x2 + 56; x3 at N5 → x3 + 12216; x4 at N1 → x4 + 4; z0 → 5; z1 → 3; z2 → 3; z3 → 5 | 75033093 |
| 3 | 1 | R C→C | F3 b, N7 b, N5 b | at F5: `b^* c^* 0 c^* 010 c^* 0 c^* b^* c^* b^*` → `0 c^* b^* c^* d^* e^* 0` | x0 at F3 → x0 + 2; x1 at N7 → x1 + 44; x2 at N5 → x2 + 24416; z0 → 3; z1 → 3; z2 → 3; z3 → 3; z4 → 2 | 299394943 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 941342 macro steps, about 10^791 machine steps, ended by budget. Each token is a run of one 4-cell block. 3665 end visits (10^175 to 10^791 steps); 1597 kinds of change, top 10 cover 56%.

Blocks: `a = 1100`, `b = 0111`, `c = 0001`, `d = 1101`, `e = 0000`, `f = 0101`, `g = 0010`, `h = 1000`, `i = 1010`, `j = 0110`, `k = 0011`, `l = 1011`, `m = 1110`, `n = 1111`, `o = 0100`, `p = 1001`

Last tape: `a^1 b^1 c^1 a^1 c^1 d^2 b^1 d^1 a^1 c^1 a^1 c^1 d^1 b^1 d^1 a^1 e^6 c^1 a^1 e^23 b^1 e^49 c^1 a^1 e^780 c^1 a^1 e^1309 c^1 a^1 e^1066938 b^1 e^7400944529 c^1 a^1 e^7337197480625 b^1 e^15057078785693819121 b^1 e^74501950498101055235222 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 256 | R C→E | N0 e | at N0: `∅` → `f^* d^* f^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 32 |
| 2 | 256 | R E→E | N0 f | at N3: `e^*` → `∅` | x0 at N0 → 2·y0 + 1 | ~1e175, ~1e178, ~1e180, … |
| 3 | 256 | R D→D | N1 e | at N0: `m^*` → `g^* m^* i^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 18 |
| 4 | 256 | R D→D | N0 i | at N3: `e^*` → `∅` | x0 at N0 → 2·y0 + 1 | ~1e176, ~1e178, ~1e181, … |
| 5 | 256 | R E→C | N1 e | at N0: `∅` → `b^* f^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1 | 28 |
| 6 | 256 | R C→C | N0 f | at N3: `e^*` → `∅` | x0 at N0 → 2·y0 + 1 | ~1e177, ~1e179, ~1e181, … |
| 7 | 255 | R D→B | none | at N0: `e^*` → `l^* i^*` | z0 → 1; z1 → 2·y0 − 1 | ~1e177, ~1e180, ~1e182, … |
| 8 | 145 | R C→C | N0 f | at N3: `a^* c^*` → `d^*` | x0 at N0 → x0 + 2; z0 → 1 | ~1e89, ~1e92, ~1e94, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---` and `python3 tools/ruledraft/deepview.py 1RB0LE_1RC0RF_0RD0RB_1RE0RC_1LA0LA_1RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 1 rules, each for every value of its variables and any tape beyond its window; together they apply to 4 of the 19998 observed consecutive visits.

- `visit_R_1` (4 visits): `L (1)^v2+2 (0)^v1+2 D> 1 0^inf` → `L (1)^v2+2 (0)^v1 1 0 1 1 1 0 1 C> 1 0^inf`
