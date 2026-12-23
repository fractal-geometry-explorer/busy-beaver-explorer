# Draft rule table: `1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Each round inserts 10 and makes one call through a word of doublers (1010) and base-3/2 digits (100/010/110), Long49b's frame; no halt in 10^4809 steps (exact round simulator).

**Why a rule table is or is not there yet.** At 10^9 steps the 171 visits to the tape ends show 101 different kinds of change (47 of them first seen in the second half); the 10 most common cover only 47%. A visit often changes the tape far from the end the head came from (53% of visits change a word in the far half; median 5 words changed, 90th percentile 65): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 85 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 6b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 173 of 173 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 101 in 171 consecutive same-side pairs; top 5 cover 44%, top 10 47%, kinds seen 3 or more times 42%. Cells not in repeated words: 16.3%.

Words: `a = 10`, `b = 101`, `c = 0`, `d = 1`, `e = 1000`, `f = 101011`, `g = 10101`, `h = 10100010`, `i = 10100010001`, `j = 101010101`

Last tape (from the left): `i^2 0 a^4 c^2 1 c^3 a^3 c^2 e^2 a^3 d^2 c^3 a^5 c^2 d^2 0 a^7 d^2 0 a^3 d^2 0 a^3 d^2 0 b^2 0 d^2 0 a^2 d^2 c^3 d^2 01 c^3 d^2 01 c^3 10 d^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 64 | R F→E | N1 b | at N0: `1` → `d^* 01 c^*` | x0 at N1 → x0 − 1; z0 → 2; z1 → 2 | 22 |
| 2 | 4 | R F→E | none | at N1: `b^* 1` → `10 d^* 01 c^*` | z0 → 3; z1 → 2 | 22 |
| 3 | 3 | R F→E | N1 a | at N0: `∅` → `01 c^*` | x0 at N1 → x0 − 1; z0 → 2 | 22 |
| 4 | 2 | R D→F | none | at N2: `01 c^*` → `0 a^*` | z0 → 3 | 26 |
| 5 | 2 | R F→E | N2 d | at N1: `0 d^*` → `01 c^*` | x0 at N2 → x0 + 1; z0 → 2 | 22 |
| 6 | 1 | R B→E | none | at N0: `10` → `a^* 0` | z0 → 2 | 12 |
| 7 | 1 | L A→A | none | at N0: `a^*` → `1 c^* 101` | z0 → 2 | 25 |
| 8 | 1 | R E→D | none | at N0: `0` → `c^* d^*` | z0 → 2; z1 → 2 | 41 |
| 9 | 1 | R D→F | N2 a | at N1: `c^*` → `∅` | x0 at N2 → x0 + 2 | 26 |
| 10 | 1 | L A→A | none | at N2: `101` → `a^* 0101` | z0 → 3 | 120 |

Accelerated run: too few events (setting 6b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD` and `python3 tools/ruledraft/deepview.py 1RB0LA_0RC---_1RD0LE_0LC0RE_1RF0RB_1LA1RD`.
