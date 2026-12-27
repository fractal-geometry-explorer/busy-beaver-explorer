# Draft rule table: `1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Chaotic two-sided bouncer: every sweep re-encodes the tape between solid blocks of 1s and alternating 1 0 1 0 stretches; all blocks stay odd and every 0 stays isolated, and a halt needs B or E to meet the wrong kind of 0.

**Why a rule table is or is not there yet.** At 10^9 steps the 12420 visits to the tape ends show 12420 different kinds of change (6210 of them first seen in the second half); the 10 most common cover only 0%. A visit often changes the tape far from the end the head came from (100% of visits change a word in the far half; median 3126 words changed, 90th percentile 5771): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 5610 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 12422 of 18161 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 12420 in 12420 consecutive same-side pairs; top 5 cover 0%, top 10 0%, kinds seen 3 or more times 0%. Cells not in repeated words: 9.4%.

Words: `a = 10`, `b = 1`, `c = 1011`, `d = 11010101`, `e = 1010101110`, `f = 1101110111`, `g = 1101010111`, `h = 010101110111`, `i = 111010101011`, `j = 111011101111`

Last tape (from the left): `b^29 0 b^21 0 b^7 0 b^3 0 b^3 0 b^3 010 b^13 0 b^3 0 b^9 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 b^3 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→D | none | at N0: `10` → `b^* 0 b^*` | z0 → 4; z1 → 2 | 19 |
| 2 | 1 | L E→E | N0 b |  | x0 at N0 → x0 + 6 | 44 |
| 3 | 1 | R D→D | none | at N0: `∅` → `a^*` | z0 → 3 | 50 |
| 4 | 1 | L E→C | none | at N0: `b^*` → `a^* b^* 0 b^* 01` | z0 → 3; z1 → 3; z2 → 3 | 52 |
| 5 | 1 | R D→C | N3 b | at N1: `a^* b^*` → `b^* 01001` | x0 at N3 → x0 + 4; z0 → 3 | 64 |
| 6 | 1 | L C→C | N0 a, N1 b | at N2: `0 b^*` → `∅` | x0 at N0 → x0 + 2; x1 at N1 → x1 + 4 | 78 |
| 7 | 1 | R C→C | N3 b | at N1: `b^* 01001` → `a^* 01` | x0 at N3 → x0 + 4; z0 → 3 | 86 |
| 8 | 1 | R C→B | N3 b, N1 a | at N0: `01` → `1` | x0 at N3 → x0 − 9; x1 at N1 → x1 + 6 | 124 |
| 9 | 1 | R B→D | none | at N3: `b^* 0 a^* 1` → `a^* b^*` | z0 → 11; z1 → 2 | 45 |
| 10 | 1 | L C→D | none | at N0: `a^* b^* 01` → `b^* 0 c^* 101` | z0 → 2; z1 → 5 | 270 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 1180778 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 2-cell block. 703 end visits (10^6 to 10^6 steps); 417 kinds of change, top 10 cover 9%.

Blocks: `a = 01`, `b = 11`, `c = 10`

Last tape: `a^1 b^1 c^14 b^1 c^3 b^1 c^3 b^3 c^4 b^1 c^1 b^1 c^3 b^1 c^3 b^1 c^1 b^1 c^3 b^1 c^11 b^1 c^3 b^1 c^7 b^1 c^1 b^1 c^1 b^1 c^1 b^1 c^1 b^1 c^6 b^2 c^1 b^1 c^10 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9 | R B→B | many F b, many F c, many M b, many M c | at M: `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` → `∅` |  | 11498, 11532, 13960, … |
| 2 | 7 | R B→B | many F b, many F c, many M b, many M c, many N b, many N c | at N0: `∅` → `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` | z0 → ? (1..2); z1 → ? (1..15); z2 → ? (1..2); z3 → ? (1..4); z4 → ? (1..2); z5 → ? (1..4); z6 → ? (1..2); z7 → ? (1..4); z8 → ? (1..2); z9 → ? (1..11); z10 → ? (1..2); z11 → ? (1..9); … | 10806, 12702, 13478, … |
| 3 | 7 | R B→B | many F b, many F c, many M b, many M c | at M: `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` → `∅` |  | 12044, 12790, 13036, … |
| 4 | 6 | R B→B | many F b, many F c, many M b, many M c | at M: `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` → `∅` |  | 10618, 11032, 12668, … |
| 5 | 6 | R B→B | many F b, many F c, many M b, many M c, many N b, many N c | at N0: `∅` → `b^* c^* b^* c^*` | z0 → ? (1..2); z1 → ? (1..4); z2 → ? (215..371); z3 → 1 | 10318, 13066, 15822, … |
| 6 | 6 | R B→B | many F b, many F c, many M b, many M c | at N7: `b^* c^* b^* c^* b^* c^* b^* c^*` → `∅` |  | 10674, 12342, 12864, … |
| 7 | 6 | R B→B | many F b, many F c, many M b, many M c, many N b, many N c | at N0: `∅` → `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` | z0 → ? (1..3); z1 → ? (1..14); z2 → ? (1..7); z3 → ? (1..4); z4 → ? (1..3); z5 → 1; z6 → ? (1..2); z7 → ? (1..4); z8 → ? (1..4); z9 → ? (1..9); z10 → ? (1..3); z11 → ? (1..6); … | 10876, 11220, 14034, … |
| 8 | 6 | R B→B | many F b, many F c, many M b, many M c, many N b, many N c | at N0: `∅` → `b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^* b^* c^*` | z0 → ? (1..3); z1 → ? (1..8); z2 → ? (1..2); z3 → ? (1..12); z4 → ? (1..3); z5 → ? (1..4); z6 → ? (1..2); z7 → ? (1..11); z8 → ? (1..2); z9 → ? (1..18); z10 → ? (1..3); z11 → ? (1..3); … | 10740, 12056, 13476, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC` and `python3 tools/ruledraft/deepview.py 1RB---_0RC1RD_1LD1LF_1LE0RB_1RF1LD_1LA0LC`.
