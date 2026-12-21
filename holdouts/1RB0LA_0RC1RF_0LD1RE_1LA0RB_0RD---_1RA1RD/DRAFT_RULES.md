# Draft rule table: `1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A two-way list of numbers (runs of 1s going right, gaps of 0s going left) with a binary-counter-like engine at the start cell; 40 event rules (A on cell 0) proved for all sizes cover 99.98% of 1.0·10^8 events in 3·10^9 steps; B> 0 1 1 (from it the machine halts) never occurs.

**Why a rule table is or is not there yet.** At 10^9 steps the 88 visits to the tape ends show 82 different kinds of change (42 of them first seen in the second half); the 10 most common cover only 18%. A visit often changes the tape far from the end the head came from (88% of visits change a word in the far half; median 4 words changed, 90th percentile 14): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 38 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 3b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 90 of 90 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 82 in 88 consecutive same-side pairs; top 5 cover 12%, top 10 18%, kinds seen 3 or more times 3%. Cells not in repeated words: 6.4%.

Words: `a = 10`, `b = 1`, `c = 0`, `d = 0100`, `e = 001`, `f = 111110111`, `g = 000001000`, `h = 111110`, `i = 000001`

Last tape (from the left): `a^2 c^2 1 c^3 a^3 c^2 1 c^3 1 c^3 1 c^3 1 c^3 a^3 c^2 a^3 c^2 1 c^3 a^19 b^4 0 b^8 0 b^5 0 b^23 0 f^2 b^2 0 b^5 0 b^17 0 b^33 0`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L A→A | N0 a, F1 e |  | x0 at N0 → x0 + 1; x1 at F1 → x1 + 1 | 23088, 45616, 90672 |
| 2 | 2 | L A→A | N0 a, N3 c | at N4: `10` → `a^*` | x0 at N0 → x0 + 1; x1 at N3 → x1 − 2; z0 → 2 | 72, 336 |
| 3 | 2 | R F→F | F5 c, N1 b | at F2: `1 c^* 1` → `a^*` | x0 at F5 → x0 − 1; x1 at N1 → x1 + 3; z0 → 3 | 757, 723181 |
| 4 | 2 | L A→A | N0 a | at F1: `c^* 10` → `e^* 0` | x0 at N0 → x0 + 1; z0 → 2 | 11824, 11571184 |
| 5 | 2 | L A→A | N0 a, N7 c, F3 c |  | x0 at N0 → x0 + 1; x1 at N7 → x1 + 3; x2 at F3 → x2 − 3 | 22518, 45046 |
| 6 | 1 | L A→A | none | at N0: `b^* 0` → `a^* c^* 10` | z0 → 2; z1 → 3 | 23 |
| 7 | 1 | R B→E | none | at N0: `10` → `a^* b^* 010` | z0 → 2; z1 → 4 | 46 |
| 8 | 1 | L A→A | N0 a | at N2: `∅` → `1 c^*` | x0 at N0 → x0 + 1; z0 → 4 | 54 |
| 9 | 1 | L A→A | N0 a, N3 c | at N4: `a^*` → `10` | x0 at N0 → x0 + 1; x1 at N3 → x1 + 2 | 110 |
| 10 | 1 | L A→A | N0 a, N3 c | at N4: `10` → `∅` | x0 at N0 → x0 + 1; x1 at N3 → x1 + 2 | 156 |

Accelerated run: too few events (setting 3b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD` and `python3 tools/ruledraft/deepview.py 1RB0LA_0RC1RF_0LD1RE_1LA0RB_0RD---_1RA1RD`.
