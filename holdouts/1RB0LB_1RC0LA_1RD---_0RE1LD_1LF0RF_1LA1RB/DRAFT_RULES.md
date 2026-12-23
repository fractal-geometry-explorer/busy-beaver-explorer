# Draft rule table: `1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer over the background 1^8 00 / (011)^3 0 carrying gliders: each event at the slow right end makes the left end emit a glider, gliders drift right, merge, and trigger the next event; halting needs a C>1 at the left end.

**Why a rule table is or is not there yet.** At 10^9 steps the 11226 visits to the tape ends show 8188 different kinds of change (3515 of them first seen in the second half); the 10 most common cover only 1%. A visit often changes the tape far from the end the head came from (30% of visits change a word in the far half; median 213 words changed, 90th percentile 2200): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (776 → 4553 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 11228 of 32836 visits (from step 151726519). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 8188 in 11226 consecutive same-side pairs; top 5 cover 0%, top 10 1%, kinds seen 3 or more times 26%. Cells not in repeated words: 0.0%.

Words: `a = 1111001111`, `b = 1`, `c = 0`

Last tape (from the left): `0 b^7 c^2 a^104 b^16 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 b^8 c^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 21 | L D→B | N2 c, N3 b | at N0: `0 b^*` → `∅` | x0 at N2 → x0 + 4; x1 at N3 → x1 + 4 | 40 |
| 2 | 7 | L A→A | N0 c, N1 b | at N0: `∅` → `1` | x0 at N0 → x0 − 3; x1 at N1 → x1 + 2 | 8 |
| 3 | 7 | L A→B | N1 c, N2 b, N4 b | at N0: `1` → `∅` | x0 at N1 → x0 + 4; x1 at N2 → x1 − 4; x2 at N4 → x2 + 4 | 89 |
| 4 | 7 | L B→D | N1 b, N3 b | at N0: `c^*` → `0` | x0 at N1 → x0 + 3; x1 at N3 → x1 + 4 | 86 |
| 5 | 6 | L D→B | none | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^*` | z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 4 | 40 |
| 6 | 6 | L D→B | N4 b | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^* c^*` | x0 at N4 → x0 + 4; z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 8; z6 → 2 | 40 |
| 7 | 6 | L D→B | N4 b | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^* c^* b^* c^*` | x0 at N4 → x0 + 4; z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 8; z6 → 2; z7 → 8; z8 → 2 | 40 |
| 8 | 6 | L D→B | none | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^*` | z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 8; z6 → 2; z7 → 8; z8 → 2; z9 → 8; z10 → 2; z11 → 4 | 40 |
| 9 | 6 | L D→B | N4 b | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` | x0 at N4 → x0 + 4; z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 8; z6 → 2; z7 → 8; z8 → 2; z9 → 8; z10 → 2 | 40 |
| 10 | 6 | L D→B | none | at N0: `0 b^* c^* a^*` → `c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^*` | z0 → 6; z1 → 8; z2 → 2; z3 → 8; z4 → 2; z5 → 8; z6 → 2; z7 → 8; z8 → 2; z9 → 8; z10 → 2; z11 → 8 | 40 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 668178 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 501 end visits (10^6 to 10^7 steps); 347 kinds of change, top 10 cover 32%.

Blocks: `a = 001100`, `b = 111111`, `c = 110011`, `d = 001111`, `e = 111100`, `f = 000011`, `g = 110000`, `h = 000001`, `i = 100110`, `j = 110110`, `k = 011011`, `l = 011001`, `m = 101101`, `n = 110111`, `o = 111110`, `p = 011110`, `q = 011111`, `r = 100111`, `s = 111001`, `t = 111000`, `u = 000111`, `v = 100001`, `w = 111011`, `x = 001101`, `y = 101100`, `z = 001110`

Last tape: `a^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 e^1 b^1 c^1 b^1 d^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 83 | L D→B | N1 r | at N0: `∅` → `h^*` | x0 at N1 → x0 − 1; z0 → 1 | 40 |
| 2 | 25 | L A→A | M c | at M: `∅` → `b^*` | x0 at M → x0 − 1; z0 → 2 | 2778, 6594, 10410, … |
| 3 | 24 | L A→A | M b | at M: `g^* e^* b^* c^*` → `b^* d^* e^*` | x0 at M → x0 + 1; z0 → 1; z1 → 1; z2 → 2 | 3838, 7654, 11470, … |
| 4 | 7 | L A→A | M e, M b |  | x0 at M → x0 − 1; x1 at M → x1 + 2 | 31080, 41574, 45390, … |
| 5 | 7 | L A→A | M e | at M: `d^* e^*` → `b^* c^* b^* d^*` | x0 at M → x0 − 1; z0 → 1; z1 → 1; z2 → 1; z3 → 2 | 32140, 42634, 46450, … |
| 6 | 3 | L A→A | M d, M c, M c | at M: `∅` → `b^* d^*` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 2; z1 → 1 | 12568, 35146, 57724 |
| 7 | 3 | L A→A | M d, M c, M e | at M: `g^*` → `b^* d^*` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at M → x2 + 1; z0 → 1; z1 → 1 | 15748, 38326, 60904 |
| 8 | 3 | L A→A | M d, M c, M d, M b | at M: `∅` → `d^* e^* b^*` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at M → x2 − 2; x3 at M → x3 + 1; z0 → 1; z1 → 1; z2 → 1 | 22214, 44792, 67370 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB` and `python3 tools/ruledraft/deepview.py 1RB0LB_1RC0LA_1RD---_0RE1LD_1LF0RF_1LA1RB`.
