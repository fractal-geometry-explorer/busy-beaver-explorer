# Draft rule table: `1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The renamed twin of 1RB0RC_1LC0RE: the same proved token model (Lean rules, checked simulator, halts_iff), and frame by frame the twin's run with a shorter right end; the resets that start each epoch are not proved. Accelerated run: no halt in 9.50e9 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 76 visits to the tape ends show 49 different kinds of change (13 of them first seen in the second half); the 10 most common cover only 49%. A visit often changes the tape far from the end the head came from (82% of visits change a word in the far half; median 3 words changed, 90th percentile 6): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 15 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 6b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 78 of 78 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 49 in 76 consecutive same-side pairs; top 5 cover 42%, top 10 49%, kinds seen 3 or more times 41%. Cells not in repeated words: 3.4%.

Words: `a = 01`, `b = 1`, `c = 010111`, `d = 0`, `e = 1100`, `f = 11110101`, `g = 11101010`, `h = 00010111`, `i = 101111`

Last tape (from the left): `10 b^33 0 b^25 0 b^3 a^8 b^2 a^3 b^4 a^22 b^4 a^15 b^2 a^3`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 13 | L C→C | N1 b, F4 a, F3 b |  | x0 at N1 → x0 + 2; x1 at F4 → x1 + 1; x2 at F3 → x2 − 2 | 878, 2138, 8606, … |
| 2 | 12 | L C→C | N1 b, F4 a, F3 b, F2 a |  | x0 at N1 → x0 + 2; x1 at F4 → x1 + 2; x2 at F3 → x2 + 2; x3 at F2 → x3 − 3 | 4310, 17246, 57566, … |
| 3 | 3 | L C→C | N1 b | at F0: `a^*` → `0 b^*` | x0 at N1 → x0 + 2; z0 → 5 | 3658, 7340050, 17661970 |
| 4 | 3 | L C→C | N1 b, N4 a, N5 b |  | x0 at N1 → x0 + 2; x1 at N4 → x1 + 1; x2 at N5 → x2 − 2 | 878, 3566, 14318 |
| 5 | 1 | R B→F | none | at N0: `10` → `b^* 0 b^*` | z0 → 2; z1 → 2 | 11 |
| 6 | 1 | L C→D | none | at N0: `101` → `b^* a^*` | z0 → 2; z1 → 3 | 30 |
| 7 | 1 | L D→C | none | at N0: `b^* a^*` → `i^* 1` | z0 → 2 | 55 |
| 8 | 1 | R F→F | N2 b | at N1: `∅` → `d^* 10 b^*` | x0 at N2 → x0 + 2; z0 → 3; z1 → 3 | 147 |
| 9 | 1 | L C→D | none | at N0: `i^* 1` → `b^* a^* b^* a^*` | z0 → 4; z1 → 3; z2 → 2; z3 → 3 | 114 |
| 10 | 1 | L D→C | N0 b, N1 a, N2 b | at N0: `∅` → `10` | x0 at N0 → x0 + 3; x1 at N1 → x1 − 1; x2 at N2 → x2 + 2 | 103 |

Accelerated run: too few events (setting 6b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA` and `python3 tools/ruledraft/deepview.py 1RB1LE_1RC0RD_1LD0RE_0LA0LC_1LC1RF_---0RA`.
