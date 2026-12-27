# Draft rule table: `1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Nested counters of 1s and 10s ticked by sweeps that are proved in Lean; the events between sweeps follow a Collatz-type walk that drifts upward (observed), so halting looks very unlikely. Deepest run so far: no halt in 8.20·10^21,040 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 15 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 6) reached about 10^112 steps; between its phase starts there are 22 kinds of change in 32 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 33042 visits (from step 154410485). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 15 in 19999 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 1`, `b = 10`

Last tape (from the left): `a^386 0 b^14 0 a^5 0 b^3 0 a^467 0 b^16 0 a^7 0 b^2 0 a^1491 0 b^16 0 a^7 0 b^2 0 a^4691 0 b^16 0 a^7 0 b^2 0 a^14695 0 b^14 0 a^5 0 b^3 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 11954 | R B→B | N3 a, N1 b |  | x0 at N3 → x0 − 2; x1 at N1 → x1 + 2 | 7378, 7386, 7394, … |
| 2 | 8027 | R B→B | N5 a, N3 b, N1 b |  | x0 at N5 → x0 − 4; x1 at N3 → x1 + 2; x2 at N1 → x2 + 1 | 118, 138, 158, … |
| 3 | 2 | R F→A | N0 a | at N0: `∅` → `0 b^* 1` | x0 at N0 → x0 − 3; z0 → 2 | 19 |
| 4 | 2 | R A→B | N3 a, N1 b | at N0: `1` → `0101` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2 | 39 |
| 5 | 2 | R B→B | N3 a, N1 b | at N0: `0101` → `0100 a^*` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2; z0 → 2 | 58 |
| 6 | 2 | R B→B | N4 a, N2 b | at N1: `0100` → `010010` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2 | 78 |
| 7 | 2 | R B→B | N4 a, N2 b | at N1: `010010` → `0100 b^*` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2; z0 → 2 | 98 |
| 8 | 1 | R B→B | M a, M b, N3 b, N1 b | at N7: `b^* 0 a^* 0` → `a^* 00` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N3 → x2 + 2; x3 at N1 → x3 + 1; z0 → 11 | 73780 |
| 9 | 1 | R B→B | N5 a | at N4: `00 b^* 0100` → `0 b^* 0 a^* 0 b^* 0 a^* 00` | x0 at N5 → x0 − 4; z0 → 2; z1 → 14715; z2 → 4; z3 → 3 | 58970 |
| 10 | 1 | R B→F | N7 a, N5 b, N0 a | at N3: `a^* 00 b^*` → `b^* 0` | x0 at N7 → x0 − 8; x1 at N5 → x1 + 4; x2 at N0 → x2 + 7354; z0 → 4 | 22240 |

**Phase level, side R.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→B | M a, M b, N1 b | at N7: `b^* 0 a^* 0 b^* 0100` → `a^* 0 b^* 0 a^* 0` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N1 → x2 + 1840; z0 → 3; z1 → 2; z2 → 7351 | 33885176 |
| 2 | 1 | R B→B | M a, M b, N5 b, N3 a, N1 b | at N0: `∅` → `0100 b^*` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N5 → x2 + 1; x3 at N3 → x3 + 11016; x4 at N1 → x4 − 1831; z0 → 3 | 81207082 |
| 3 | 1 | R B→B | M a, M b, M a, N5 a, N3 b | at N2: `0100 b^*` → `∅` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at M → x2 + 2; x3 at N5 → x3 + 16; x4 at N3 → x4 + 4589 | 211489406 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 146239 macro steps, about 10^112 machine steps, ended by budget. Each token is a run of one 6-cell block. 1777 end visits (10^65 to 10^112 steps); 137 kinds of change, top 10 cover 51%.

Blocks: `a = 000111`, `b = 111111`, `c = 111110`, `d = 101010`, `e = 101001`, `f = 111101`, `g = 010100`, `h = 100111`, `i = 010011`, `j = 111010`, `k = 010101`, `l = 001111`, `m = 011111`, `n = 110101`, `o = 011101`, `p = 100101`, `q = 100100`, `r = 001010`, `s = 001110`, `t = 010010`, `u = 011100`, `v = 110010`, `w = 111100`

Last tape: `a^1 b^63 c^1 d^4 e^1 f^1 g^1 b^77 c^1 d^5 h^1 f^1 i^1 b^248 d^5 e^1 b^1 g^1 b^781 c^1 d^5 h^1 f^1 i^1 b^2447 j^1 d^5 e^1 b^1 k^1 l^1 b^19149 d^5 e^1 b^1 g^1 b^59848 j^1 d^5 m^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 129 | R B→A | N1 b | at N0: `∅` → `d^* t^*` | x0 at N1 → x0 − 2; z0 → 2; z1 → 1 | 112 |
| 2 | 126 | R A→A | N3 b, N1 d | at N0: `∅` → `d^*` | x0 at N3 → ? (Δ −~1e55..-2); x1 at N1 → ? (Δ 2..~1e55); z0 → ? (1..~1e55) | 234, ~1e65, ~1e66, … |
| 3 | 119 | R C→E | N1 b | at N0: `c^*` → `∅` | x0 at N1 → x0 + 1 | 2 |
| 4 | 119 | R E→A | N0 b | at N0: `∅` → `c^* d^* q^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 1 | 56 |
| 5 | 116 | R F→A | N2 b | at N0: `e^*` → `d^* e^* r^*` | x0 at N2 → x0 − 2; z0 → 2; z1 → 1; z2 → 1 | 174 |
| 6 | 68 | R A→A | N4 b, N2 d | at N0: `∅` → `d^*` | x0 at N4 → ? (Δ −~1e54..-2); x1 at N2 → ? (Δ 2..~1e54); z0 → ? (1..~1e54) | 354, ~1e64, ~1e66, … |
| 7 | 63 | R A→A | N0 d | at N1: `b^*` → `∅` | x0 at N0 → x0 + 2·y0 | ~1e33, ~1e34, ~1e34, … |
| 8 | 62 | R A→A | none | at N3: `b^* c^* d^* t^*` → `c^* d^* t^* d^*` | z0 → 1; z1 → y0 + 2; z2 → 1; z3 → 1/2·y0 | ~1e67, ~1e67, ~1e67, … |

**Phase level, side R.** 33 phase starts, 22 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | R B→C | N5 b, N4 d, N1 b | at N3: `k^* i^*` → `m^* k^* l^* b^* j^* d^* p^* g^*` | x0 at N5 → x0 − 2; x1 at N4 → x1 + 2; x2 at N1 → 5/4·x2 − 3/4; z0 → 1; z1 → 1; z2 → 1; z3 → 5/4·x0 − 11/4; z4 → 1; z5 → 2; z6 → 1; z7 → 1 | ~1e79, ~1e107, ~1e108, … |
| 2 | 4 | R A→B | M b | at N7: `j^* d^* p^* g^* b^* c^* d^* t^*` → `c^* d^* h^* g^* b^* d^* k^* i^* b^* c^*` | x0 at M → x0 − 1; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → 1/2·x0 − 2; z5 → 3; z6 → 1; z7 → 1; z8 → 1/4·x0 − 3/2; z9 → 1 | ~1e76, ~1e86, ~1e106, … |
| 3 | 3 | R C→A | N6 b | at N5: `j^* d^* p^* g^* b^* c^*` → `c^* d^* h^* g^* b^* j^* d^* p^* g^* b^* c^* d^* t^*` | x0 at N6 → x0 − 1; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → 1/2·x0 − 2; z5 → 1; z6 → 2; z7 → 1; z8 → 1; z9 → 1/4·x0 − 3; z10 → 1; … | ~1e108, ~1e109, ~1e110 |
| 4 | 2 | R F→B | M b, N6 d | at N4: `k^* l^* b^* c^* e^*` → `f^* g^* b^* d^* k^* i^* b^* c^*` | x0 at M → x0 − 2; x1 at N6 → x1 + 2; z0 → 1; z1 → 1; z2 → ? (~1e44..~1e54); z3 → 3; z4 → 1; z5 → 1; z6 → ? (~1e44..~1e53); z7 → 1 | ~1e91, ~1e109 |
| 5 | 1 | R F→B | M b | at N7: `c^* d^* e^* k^* l^* b^* c^* e^*` → `d^* e^* b^* g^* b^* d^* h^* b^* n^* i^* b^* c^* d^* h^* g^* b^* d^* e^* b^* g^* b^* d^* e^* n^* l^* b^* j^* d^* o^* i^* b^* c^* d^* h^* g^* b^* c^* d^* e^* b^* n^* i^* b^* c^* d^* h^* g^* b^* d^* e^* b^* g^* b^* d^* e^* n^* l^* b^* d^* m^* f^* g^* b^* d^* e^* n^* l^* b^* d^* m^* f^* g^* b^* d^* e^* b^* g^* b^* c^* d^* e^* f^* g^* b^* c^* d^* h^* g^* b^* d^* k^* i^* b^* c^*` | x0 at M → x0 − 2; z0 → 5; z1 → 1; z2 → 1; z3 → 1; z4 → ~1e33; z5 → 8; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → ~1e35; … | ~1e80 |
| 6 | 1 | R C→A | N6 b | at N5: `j^* d^* p^* g^* b^* c^*` → `c^* d^* h^* g^* b^* j^* d^* h^* n^* i^* b^* c^* d^* h^* g^* b^* d^* e^* n^* l^* b^* j^* d^* m^* n^* l^* b^* j^* d^* o^* i^* b^* c^* d^* h^* g^* b^* d^* e^* n^* l^* b^* d^* m^* k^* l^* b^* c^* d^* e^* f^* g^* b^* j^* d^* e^* b^* k^* l^* b^* j^* d^* m^* n^* l^* b^* j^* d^* o^* i^* b^* c^* d^* h^* g^* b^* d^* e^* n^* l^* b^* d^* m^* k^* l^* b^* d^* e^* n^* l^* b^* c^* d^* h^* g^* b^* j^* d^* p^* g^* b^* c^* d^* t^*` | x0 at N6 → x0 − 1; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → ~1e38; z5 → 1; z6 → 4; z7 → 1; z8 → 1; z9 → 1; z10 → ~1e38; … | ~1e80 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC` and `python3 tools/ruledraft/deepview.py 1RB0RE_1LC0RA_0LD0LB_1RE0LB_1RF---_0RB0RC`.
