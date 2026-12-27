# Draft rule table: `1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A binary counter in the left word of a proved token model (Lean: rules, checked simulator, halts_iff); overflows double exactly, a marker walks a track of 0s, and a reset at the end of each epoch rewrites the tape; the reset is not proved. Accelerated run: no halt in 1.34e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 77 visits to the tape ends show 52 different kinds of change (17 of them first seen in the second half); the 10 most common cover only 46%. A visit often changes the tape far from the end the head came from (78% of visits change a word in the far half; median 4 words changed, 90th percentile 8): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 21 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 6b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 79 of 79 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 52 in 77 consecutive same-side pairs; top 5 cover 39%, top 10 46%, kinds seen 3 or more times 34%. Cells not in repeated words: 8.7%.

Words: `a = 10`, `b = 1`, `c = 10101011`, `d = 010111`, `e = 01011100`, `f = 0`, `g = 1100`, `h = 11110101`, `i = 10111111`, `j = 101111`

Last tape (from the left): `10 b^33 0 b^25 0 b^3 0 a^7 b^3 0 a^2 b^5 0 a^21 b^5 0 a^14 b^3 0 a^2 b^3`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 12 | L B→B | N1 b, F7 a, F6 b |  | x0 at N1 → x0 + 2; x1 at F7 → x1 + 1; x2 at F6 → x2 − 2 | 2138, 8606, 34478, … |
| 2 | 11 | L B→B | N1 b, F7 a, F6 b, F4 a |  | x0 at N1 → x0 + 2; x1 at F7 → x1 + 2; x2 at F6 → x2 + 2; x3 at F4 → x3 − 3 | 4310, 17246, 68990, … |
| 3 | 3 | L B→B | N1 b, N5 a, N6 b |  | x0 at N1 → x0 + 2; x1 at N5 → x1 + 1; x2 at N6 → x2 − 2 | 878, 3566, 14318 |
| 4 | 2 | L B→B | N1 b, F0 b | at F1: `a^*` → `∅` | x0 at N1 → x0 + 2; x1 at F0 → x1 + 4 | 3658, 17661970 |
| 5 | 2 | L B→B | N1 b, N5 a, N6 b, M a |  | x0 at N1 → x0 + 2; x1 at N5 → x1 + 2; x2 at N6 → x2 + 2; x3 at M → x3 − 3 | 446, 1790 |
| 6 | 1 | R B→D | none | at N0: `10` → `b^* f^* 101` | z0 → 2; z1 → 2 | 24 |
| 7 | 1 | L C→E | none | at N0: `∅` → `0 b^* 0 b^*` | z0 → 3; z1 → 3 | 41 |
| 8 | 1 | L E→C | none | at N2: `b^* 0` → `a^*` | z0 → 2 | 8 |
| 9 | 1 | L C→B | none | at N0: `b^* 0 a^*` → `j^*` | z0 → 2 | 55 |
| 10 | 1 | R D→D | N2 b, N1 f | at N0: `∅` → `10 b^* f^*` | x0 at N2 → x0 + 2; x1 at N1 → x1 + 1; z0 → 3; z1 → 2 | 157 |

Accelerated run: too few events (setting 6b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD` and `python3 tools/ruledraft/deepview.py 1RB0RC_1LC0RE_0LD0LB_1RA1LE_1LB1RF_---0RD`.
