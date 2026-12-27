# Draft rule table: `1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A Fibonacci counter of z digits on the left and a number in fixed slots of the word W advanced by the same ticks; each overflow (gaps growing by the golden ratio) adds to W what the counter counted, and rare restructures rebuild W. Halts only at the right edge (Lean); open, no halt in 1.63*10^4920 steps (exact accelerated run).

**Why a rule table is or is not there yet.** At 10^9 steps the 162 visits to the tape ends show 161 different kinds of change (81 of them first seen in the second half); the 10 most common cover only 7%. A visit often changes the tape far from the end the head came from (65% of visits change a word in the far half; median 10 words changed, 90th percentile 25): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 55 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 5b, about 10^6 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 164 of 164 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 161 in 162 consecutive same-side pairs; top 5 cover 4%, top 10 7%, kinds seen 3 or more times 0%. Cells not in repeated words: 8.4%.

Words: `a = 1`, `b = 101111`, `c = 10`, `d = 110`, `e = 1110`, `f = 111110111111`, `g = 1100`, `h = 1111101111`, `i = 11111010`

Last tape (from the left): `c^32 a^5 0 a^7 0 a^5 0 c^3 a^5 0 a^5 0 a^5 0 a^7 0 c^4 a^11 0 a^5 0 a^5 0 b^5 a^7 0 a^5 0 a^5 0 a^19 010 a^11 0 a^11 0 c^2 a^17 0 c^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L C→A | N4 a | at N0: `a^* 0 a^* 0` → `10` | x0 at N4 → x0 + 8 | 29 |
| 2 | 1 | L A→C | N0 a |  | x0 at N0 → x0 + 3 | 10 |
| 3 | 1 | R B→B | none | at N0: `10` → `d^* a^*` | z0 → 2; z1 → 2 | 23 |
| 4 | 1 | L C→A | N0 a | at N0: `∅` → `10` | x0 at N0 → x0 + 3 | 27 |
| 5 | 1 | R B→E | none | at N1: `d^* a^*` → `a^* 0 d^* 1` | z0 → 4; z1 → 2 | 36 |
| 6 | 1 | L A→C | N1 a | at N0: `10` → `a^* 0 a^* 0` | x0 at N1 → x0 − 2; z0 → 2; z1 → 3 | 36 |
| 7 | 1 | R E→E | N1 d |  | x0 at N1 → x0 + 2 | 71 |
| 8 | 1 | L A→C | N1 a | at N0: `10` → `a^* 0 a^* 0 a^* 0` | x0 at N1 → x0 − 8; z0 → 2; z1 → 3; z2 → 5 | 50 |
| 9 | 1 | R E→B | N1 d | at N0: `1` → `a^* 0 a^* 0 a^*` | x0 at N1 → x0 − 1; z0 → 4; z1 → 2; z2 → 2 | 93 |
| 10 | 1 | L A→A | N3 a | at N0: `10 a^* 0` → `c^* a^* 0 a^* 010` | x0 at N3 → x0 + 2; z0 → 2; z1 → 5; z2 → 5 | 76 |

Accelerated run: too few events (setting 5b, 10^6 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC` and `python3 tools/ruledraft/deepview.py 1RB1LC_1LA1RD_1LA0LA_1LD0RE_0RF1RB_---0RC`.
