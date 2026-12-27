# Draft rule table: `1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Every excursion sends a pass left that rewrites 1s three at a time and ends at the first block of length ≡ 0 or 1 (mod 3); the machine halts only if a pass ends on the leftmost block when its length is a multiple of 3. The deepest passes creep towards the left end like a counter; no halt in 10^16 steps; with 6 to 10 counter pairs instead of 333 it halts (Lean). Accelerated run: no halt in 2.71e15 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19999 visits to the tape ends show 2560 different kinds of change (1021 of them first seen in the second half); the 10 most common cover only 57%. Changes stay near the ends (only 0% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 22726 visits (from step 11368524). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 2560 in 19999 consecutive same-side pairs; top 5 cover 48%, top 10 57%, kinds seen 3 or more times 88%. Cells not in repeated words: 0.1%.

Words: `a = 10`, `b = 1`, `c = 1011`, `d = 111011`, `e = 101110`, `f = 11111110`, `g = 11111010`, `h = 10101110`

Last tape (from the left): `b^2 0 b^5 0 a^4 b^3 010 b^5 0 b^5 0 a^2 b^3 0 a^3 b^5 0 a^2 b^3 0 a^2 b^11 0 b^5 0 a^278 b^5 0 b^3 0 b^3 0 b^7 010 b^7 010 b^5 0 b^5 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3764 | R B→B | N3 b, N1 a | at N4: `010` → `0` | x0 at N3 → x0 + 2; x1 at N1 → x1 + 1 | 9426, 9442, 9458, … |
| 2 | 2599 | R B→B | N4 a, N3 b, N1 a |  | x0 at N4 → x0 − 1; x1 at N3 → x1 + 2; x2 at N1 → x2 + 1 | 9418, 9450, 9482, … |
| 3 | 1558 | R B→B | N3 b, N1 a | at N5: `0 a^*` → `010` | x0 at N3 → x0 + 2; x1 at N1 → x1 + 1 | 9434, 9466, 9530, … |
| 4 | 1100 | R B→B | N6 b, N3 b, N1 a | at N5: `0 a^*` → `010` | x0 at N6 → x0 + 4; x1 at N3 → x1 − 2; x2 at N1 → x2 + 1 | 9472, 9536, 9600, … |
| 5 | 566 | R B→B | none | at N6: `b^* 0 a^* b^* 0` → `g^*` | z0 → 2 | 9626, 9754, 10010, … |
| 6 | 548 | R B→B | N3 b, N1 a | at N4: `a^*` → `b^* 010` | x0 at N3 → x0 − 2; x1 at N1 → x1 + 1; z0 → 5 | 9568, 9696, 9952, … |
| 7 | 531 | R B→B | N1 a | at N2: `e^*` → `c^* b^* 0` | x0 at N1 → x0 + 1; z0 → 2; z1 → 3 | 9538, 9666, 9922, … |
| 8 | 325 | R B→B | N4 a, N1 a | at N2: `∅` → `010 b^*` | x0 at N4 → x0 − 3; x1 at N1 → x1 + 1; z0 → 3 | 9504, 9760, 10016, … |
| 9 | 264 | R B→B | N7 b, N3 b, N1 a | at N5: `b^* 0` → `a^*` | x0 at N7 → x0 + 4; x1 at N3 → x1 − 2; x2 at N1 → x2 + 1; z0 → 2 | 9580, 10092, 10348, … |
| 10 | 244 | R B→B | M b, N3 b, N1 a | at N7: `b^* 0 b^* 0` → `a^*` | x0 at M → x0 + y0 + 1; x1 at N3 → x1 − 2; x2 at N1 → x2 + 1; z0 → 3 | 9472, 9728, 9984, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 232441 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 396 kinds of change, top 10 cover 78%.

Blocks: `a = 01`, `b = 10`, `c = 11`

Last tape: `a^1 b^1 c^2 b^5 c^1 b^2 c^2 b^1 c^2 b^3 c^1 b^4 c^2 b^3 c^1 b^3 c^5 b^1 c^2 b^280 c^2 b^1 c^2 b^6 c^1 b^1 c^1 b^1 c^1 b^4 c^7 b^1 c^2 b^5 c^1 b^1 c^1 b^2 c^2 b^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2000 | R B→B | N3 b, N2 c, N1 b |  | x0 at N3 → x0 − 1; x1 at N2 → x1 + 1; x2 at N1 → x2 + 1 | 42274, 42282, 42290, … |
| 2 | 250 | R B→B | N4 c, N3 b, N2 c, N1 b |  | x0 at N4 → x0 + 2; x1 at N3 → x1 − 1; x2 at N2 → x2 − 1; x3 at N1 → x3 + 1 | 42304, 42368, 42432, … |
| 3 | 250 | R B→B | N3 b, N1 b | at N0: `∅` → `b^* c^*` | x0 at N3 → x0 − 3; x1 at N1 → 2; z0 → x1 + 1; z1 → 1 | 42336, 42400, 42464, … |
| 4 | 127 | R B→B | M c, N7 b, N5 b | at N3: `b^* c^* b^* c^*` → `∅` | x0 at M → x0 + 2; x1 at N7 → x2 + 3; x2 at N5 → y2 + 1 | 42340, 42408, 42496, … |
| 5 | 125 | R B→B | N6 c, N5 b, N4 c, N3 b, N2 c | at N1: `b^* c^*` → `∅` | x0 at N6 → x0 + 2; x1 at N5 → x1 + 2; x2 at N4 → x2 − 1; x3 at N3 → y0 + 1; x4 at N2 → x4 − 1 | 42348, 42476, 42604, … |
| 6 | 125 | R B→B | N5 b, N3 b, N2 c, N1 b |  | x0 at N5 → x0 − 1; x1 at N3 → x1 + 2; x2 at N2 → x2 − 1; x3 at N1 → x3 + 1 | 42412, 42540, 42668, … |
| 7 | 123 | R B→B | N7 b, N6 c, N5 b, N3 b, N2 c | at N1: `b^* c^*` → `∅` | x0 at N7 → x0 − 1; x1 at N6 → x1 + 1; x2 at N5 → x2 + 3; x3 at N3 → y0 + 1; x4 at N2 → x4 − 1 | 42368, 42596, 42624, … |
| 8 | 36 | R B→B | N5 b, N4 c, N3 b, N2 c, N1 b | at N0: `∅` → `b^* c^* b^* c^*` | x0 at N5 → ? (Δ -3..-1); x1 at N4 → ? (Δ -4..-2); x2 at N3 → ? (Δ -1..2); x3 at N2 → x3 − 1; x4 at N1 → 1; z0 → ? (2..3); z1 → 1; z2 → x4 + 1; z3 → 1 | 42754, 43266, 43778, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC` and `python3 tools/ruledraft/deepview.py 1RB0RB_1LC1RA_0LE1LD_0RE1LF_---1LA_1LD0LC`.
