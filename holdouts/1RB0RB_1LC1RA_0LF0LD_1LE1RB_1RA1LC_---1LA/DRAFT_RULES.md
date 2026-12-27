# Draft rule table: `1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Every excursion sends a pass left that shifts blocks of 1s one cell right until it meets a block of length 1; the machine halts only if the pass reaches the leftmost block when it has length 1. The deepest passes creep towards the left end like a counter; no halt in 1.3·10^11 steps. Accelerated run: no halt in 7.44e15 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 15902 visits to the tape ends show 306 different kinds of change (51 of them first seen in the second half); the 10 most common cover only 57%. Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 39 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^9 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 15904 of 15904 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 306 in 15902 consecutive same-side pairs; top 5 cover 41%, top 10 57%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.1%.

Words: `a = 111110`, `b = 101110`, `c = 1`, `d = 0111`, `e = 10`, `f = 10101111`, `g = 11101111`

Last tape (from the left): `c^4 0 e^3 c^3 d^3 0 e^2 c^3 0 e^2 c^3 0 b^11 c^3 0 c^3 01 d^3 010 c^3 010 c^5 d^2 c^4 0 e^3 c^3 0 c^3 0 e^3 c^5 010 c^11 0 c^7 0 a^5268 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2069 | R B→B | N6 c, N3 c | at N4: `e^*` → `∅` | x0 at N6 → x0 + 2; x1 at N3 → x1 + 4 | 88, 136, 184, … |
| 2 | 1655 | R B→B | none | at N3: `c^* 010` → `e^* c^* 0` | z0 → 2; z1 → 3 | 72, 120, 168, … |
| 3 | 969 | R B→B | N6 c, N1 a | at N4: `e^* c^* 0` → `c^* 010` | x0 at N6 → x0 + 2; x1 at N1 → x1 + 1; z0 → 3 | 128, 176, 224, … |
| 4 | 961 | R B→B | N3 c, N1 a | at N2: `010` → `01 d^* c^* 0` | x0 at N3 → x0 − 2; x1 at N1 → x1 − 1; z0 → 2; z1 → 2 | 144, 192, 288, … |
| 5 | 803 | R B→B | N3 c, N1 a | at N6: `c^* 01 d^*` → `e^*` | x0 at N3 → x0 + 5; x1 at N1 → x1 + 1; z0 → 2 | 112, 160, 304, … |
| 6 | 661 | R B→B | N7 e, N6 c, N1 a | at N5: `01 d^* c^*` → `∅` | x0 at N7 → x0 + 2; x1 at N6 → x1 + 4; x2 at N1 → x2 + 1 | 160, 208, 352, … |
| 7 | 521 | R B→B | none | at N2: `b^*` → `e^* c^* 0` | z0 → 3; z1 → 7 | 64, 112, 256, … |
| 8 | 497 | R B→B | none | at N4: `010 c^* 010` → `0 b^*` | z0 → 2 | 48, 96, 240, … |
| 9 | 496 | R B→B | N1 a | at N3: `c^* 010` → `01 d^* c^* 0` | x0 at N1 → x0 − 1; z0 → 2; z1 → 2 | 192, 240, 384, … |
| 10 | 495 | R B→B | none | at N3: `d^* 010` → `0 c^* 0 e^* c^* 0` | z0 → 3; z1 → 2; z2 → 3 | 72, 264, 312, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 150403 macro steps, about 10^9 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^8 to 10^9 steps); 175 kinds of change, top 10 cover 73%.

Blocks: `a = 011110`, `b = 101010`, `c = 111011`, `d = 101110`, `e = 111010`, `f = 101011`, `g = 101111`, `h = 111111`, `i = 111110`

Last tape: `a^1 b^1 c^1 d^1 e^1 d^1 f^12 d^1 e^1 c^1 d^1 i^1 e^1 c^1 i^1 g^2 h^2 i^1 d^1 g^1 f^1 c^7025`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1499 | R B→B | N0 c | at N2: `g^*` → `c^*` | x0 at N0 → x0 + 1; z0 → 1 | 218064, 218208, 218496, … |
| 2 | 250 | R B→B | N0 c | at N3: `b^* c^*` → `c^* g^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1 | 218304, 219456, 220608, … |
| 3 | 250 | R B→B | N3 c, N0 c | at N2: `g^*` → `∅` | x0 at N3 → x0 + 1; x1 at N0 → x1 + 1 | 218352, 219504, 220656, … |
| 4 | 250 | R B→B | N2 g, N0 c | at N1: `∅` → `c^*` | x0 at N2 → x0 − 1; x1 at N0 → x1 + 1; z0 → 1 | 218640, 219792, 220944, … |
| 5 | 125 | R B→B | N0 c | at N4: `i^* d^* c^*` → `e^* h^* g^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1 | 218032, 220336, 222640, … |
| 6 | 125 | R B→B | N4 f, N0 c | at N3: `e^* c^*` → `g^*` | x0 at N4 → x0 + 1; x1 at N0 → x1 + 1; z0 → 1 | 218880, 221184, 223488, … |
| 7 | 125 | R B→B | N0 c | at N4: `b^* d^* c^*` → `d^* h^* g^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 1; z2 → 1 | 219184, 221488, 223792, … |
| 8 | 125 | R B→B | N0 c | at N4: `b^* i^* c^*` → `c^* g^*` | x0 at N0 → x0 + 1; z0 → 1; z1 → 2 | 219768, 222072, 224376, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA` and `python3 tools/ruledraft/deepview.py 1RB0RB_1LC1RA_0LF0LD_1LE1RB_1RA1LC_---1LA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 2947 of the 15902 observed consecutive visits.

- `visit_R_1` (164 visits): `L (101110)^v4+2 (1)^v3+2 0 1 0 (111110)^v1+2 B> 1 0^inf` → `L (101110)^v4+2 (1)^v3 0 1 0 1 1 1 0 1 1 1 1 1 0 (111110)^v1+1 B> 1 0^inf`
- `visit_R_2` (331 visits): `L (10)^v4+2 (1)^v3+2 0 1 0 (111110)^v1+2 B> 1 0^inf` → `L (10)^v4+2 (1)^v3 0 1 0 1 1 1 0 1 1 1 1 1 0 (111110)^v1+1 B> 1 0^inf`
- `visit_R_3` (1957 visits): `L 0 (1)^v3+2 0 1 0 (111110)^v1+2 B> 1 0^inf` → `L 0 (1)^v3 0 1 0 1 1 1 0 1 1 1 1 1 0 (111110)^v1+1 B> 1 0^inf`
- `visit_R_4` (495 visits): `L 0 1 (0111)^v3+2 0 1 0 (111110)^v1+2 B> 1 0^inf` → `L 0 1 (0111)^v3+1 0 1 0 1 0 1 1 1 0 (111110)^v1+2 B> 1 0^inf`
