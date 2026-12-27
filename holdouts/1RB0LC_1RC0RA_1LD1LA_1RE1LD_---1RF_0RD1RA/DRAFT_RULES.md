# Draft rule table: `1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of digits 1^(4m+1) 0 with a big block at the right end that gains four 1s per period while the period doubles; the only near misses of the halt (F> 0 0 1) come right after visits to the left end. Accelerated run: no halt in 6.23e29 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 129 visits to the tape ends show 73 different kinds of change (28 of them first seen in the second half); the 10 most common cover only 51%. A visit often changes the tape far from the end the head came from (54% of visits change a word in the far half; median 4 words changed, 90th percentile 13): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 23 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 2b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 131 of 131 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 73 in 129 consecutive same-side pairs; top 5 cover 44%, top 10 51%, kinds seen 3 or more times 41%. Cells not in repeated words: 8.6%.

Words: `a = 1`, `b = 10`, `c = 1110`, `d = 111011111111`

Last tape (from the left): `a^4 0 b^22 a^2 0 b^5 a^5 0 b^3 a^9 010 a^5 0 a^13 010 a^9 010 a^5 010 a^5 0 a^101 0100`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 44 | R A→A | N3 a | at N2: `0 b^* 0` → `0100` | x0 at N3 → x0 + 4 | 22 |
| 2 | 6 | R A→A | F0 b, F3 b | at N0: `0100` → `0 b^* 0` | x0 at F0 → x0 − 2; x1 at F3 → x1 + 2; z0 → 2 | 459930, 919858, 1839714, … |
| 3 | 3 | L A→C | none | at N0: `a^* 0 b^* a^*` → `b^*` | z0 → y1 + 4 | 62, 98, 146 |
| 4 | 2 | R A→A | none | at N1: `b^* 0` → `a^* 0100` | z0 → ? (4..5) | 22 |
| 5 | 2 | L A→C | N2 b, N3 a | at N0: `a^* 0` → `∅` | x0 at N2 → x0 + 4; x1 at N3 → x1 − 3 | 56, 260 |
| 6 | 2 | L D→C | N2 b, F1 c | at N0: `a^* 0` → `∅` | x0 at N2 → x0 + 2; x1 at F1 → x1 + 1 | 15127, 117741575 |
| 7 | 2 | R A→A | F0 b, F1 a | at N0: `0100` → `0 b^* 0` | x0 at F0 → x0 + 3; x1 at F1 → x1 − 3; z0 → 2 | 30318, 235483274 |
| 8 | 2 | R A→A | F0 a | at N0: `0100` → `0 b^* 0` | x0 at F0 → x0 + 1; z0 → 2 | 120756, 7345652 |
| 9 | 2 | L C→A | N0 b, F2 a | at N0: `∅` → `a^* 0` | x0 at N0 → x0 − 1; x1 at F2 → x1 + 4; z0 → 2 | 120783, 7345679 |
| 10 | 1 | R B→A | none | at N0: `10` → `b^* 0` | z0 → 2 | 15 |

Accelerated run: too few events (setting 2b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA` and `python3 tools/ruledraft/deepview.py 1RB0LC_1RC0RA_1LD1LA_1RE1LD_---1RF_0RD1RA`.
