# Draft rule table: `1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Open; decoded. Between restructures the tape is two binary counters in four-cell digits driven by one tick: a left counter whose period doubles (the growing block) and a long right counter W that gains 2^(j-1) per period; Lean (kernel) proves the tick and the overflow-to-overflow step. A restructure comes when W overflows (steps 1.35·10^6, 1.51·10^11, 1.94·10^15, 3.36·10^23); halting needs the word 1 0 B>1, which no tick can make and which never came close in 1.6·10^11 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 81 visits to the tape ends show 66 different kinds of change (33 of them first seen in the second half); the 10 most common cover only 28%. A visit often changes the tape far from the end the head came from (51% of visits change a word in the far half; median 3 words changed, 90th percentile 9): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 39 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 83 of 83 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 66 in 81 consecutive same-side pairs; top 5 cover 16%, top 10 28%, kinds seen 3 or more times 11%. Cells not in repeated words: 4.3%.

Words: `a = 1`, `b = 01`, `c = 11111010`, `d = 111110`, `e = 0`

Last tape (from the left): `a^2 0 a^93 0 a^5 b^4 a^4 b^2 a^4 b^2 a^4 b^2 a^4 b^2 a^4 b^5 a^4 0 a^5 b^4 a^4 0 a^5 b^9 a^4 0 d^2 1 b^2 a^8 0 d^2 1 b^3 a^4 0 a^5 b^9 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L D→D | N1 b | at N1: `∅` → `0 d^* 1` | x0 at N1 → x0 − 5; z0 → 2 | 56 |
| 2 | 3 | L D→D | N2 a, F3 b, F2 a |  | x0 at N2 → x0 + 4; x1 at F3 → x1 − 2; x2 at F2 → x2 + 4 | 2674, 10732, 37150 |
| 3 | 3 | L D→D | N2 a, M b, M a |  | x0 at N2 → x0 + 4; x1 at M → x1 − 2; x2 at M → x2 + 4 | 8692, 34804, 139252 |
| 4 | 2 | L C→D | N1 b | at N0: `1` → `a^*` | x0 at N1 → x0 − 1; z0 → 6 | 13 |
| 5 | 2 | L D→D | N4 b | at N2: `d^* 1` → `a^* 0 a^*` | x0 at N4 → x0 − 1; z0 → 9; z1 → 9 | 124 |
| 6 | 2 | L D→D | N2 a, N4 a, N6 a | at N5: `b^*` → `0` | x0 at N2 → x0 + 4; x1 at N4 → x1 + 4; x2 at N6 → x2 + 1 | 260, 1076 |
| 7 | 2 | L D→D | N2 a, N4 a, N5 b |  | x0 at N2 → x0 + 4; x1 at N4 → x1 + 4; x2 at N5 → x2 − 2 | 260, 532 |
| 8 | 2 | L D→D | N0 a, N2 a, N3 b | at N1: `0` → `b^*` | x0 at N0 → x0 − 1; x1 at N2 → x1 − 1; x2 at N3 → x2 − 2; z0 → 4 | 35 |
| 9 | 2 | L D→D | N2 a | at N1: `b^*` → `0 a^* 0` | x0 at N2 → x0 + 5; z0 → 5 | 56 |
| 10 | 2 | L D→D | N2 a, M a, M b, M a |  | x0 at N2 → x0 + 4; x1 at M → x1 − 8; x2 at M → x2 + 2; x3 at M → x3 + 4 | 4356, 17412 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 2652132 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 2-cell block. 38 end visits (10^6 to 10^7 steps); 15 kinds of change, top 10 cover 86%.

Blocks: `a = 01`, `b = 10`, `c = 00`, `d = 11`

Last tape: `a^1 d^36 a^1 d^2 a^4 d^2 a^2 d^2 a^2 d^2 a^2 d^2 a^2 d^2 a^5 d^2 a^1 d^2 a^7 d^2 a^1 d^2 a^6 d^2 a^1 d^2 a^6 d^4 a^1 d^2 a^1 d^2 a^4 d^2 a^1 d^2 a^9 b^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 17 | L C→B | N0 a, N1 d |  | x0 at N0 → x0 − 1; x1 at N1 → x1 + 2 | 10 |
| 2 | 4 | L B→C | N0 a, M a, M d |  | x0 at N0 → x0 + 1; x1 at M → x1 − 2; x2 at M → x2 + 2 | 8682, 34794, 139242, … |
| 3 | 2 | L B→C | many F a, many M a, many M d, many N a | at F2: `d^* a^*` → `∅` |  | 266, 557084 |
| 4 | 2 | L B→C | many F a, many M a, many M d, many N a | at F0: `∅` → `d^* a^*` | z0 → 2; z1 → 9 | 69626, 278514 |
| 5 | 1 | R E→B | N2 d | at N1: `b^* c^*` → `∅` | x0 at N2 → x0 + 3 | 8 |
| 6 | 1 | L C→B | many F a, many M a, many M d, many N a | at F0: `∅` → `d^* a^*` | z0 → 2; z1 → 9 | 10 |
| 7 | 1 | L B→C | N0 a, N2 a, N3 d |  | x0 at N0 → x0 + 1; x1 at N2 → x1 − 2; x2 at N3 → x2 + 2 | 46 |
| 8 | 1 | L B→C | N0 a, N3 d, N5 d |  | x0 at N0 → x0 + 1; x1 at N3 → x1 − 2; x2 at N5 → x2 + 2 | 122 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---` and `python3 tools/ruledraft/deepview.py 1RB1RA_1LC1LE_1RA1LD_0LB0LC_1LF0RE_1LB---`.
