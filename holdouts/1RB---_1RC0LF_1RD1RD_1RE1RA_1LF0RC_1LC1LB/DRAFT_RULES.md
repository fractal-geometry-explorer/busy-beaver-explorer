# Draft rule table: `1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of numbers 1^(3m+2) 0 run in phases: each record doubles the time, a 0 is appended at the right and a carry walks left; each phase ends with a visit to the left end, where halting would have to happen.

**Why a rule table is or is not there yet.** At 10^9 steps the 153 visits to the tape ends show 108 different kinds of change (44 of them first seen in the second half); the 10 most common cover only 35%. A visit often changes the tape far from the end the head came from (79% of visits change a word in the far half; median 5 words changed, 90th percentile 33): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 51 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 3b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 155 of 155 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 108 in 153 consecutive same-side pairs; top 5 cover 22%, top 10 35%, kinds seen 3 or more times 35%. Cells not in repeated words: 5.3%.

Words: `a = 1`, `b = 011111`, `c = 10`, `d = 110`, `e = 111110111`, `f = 110111111110`, `g = 010`, `h = 010010101010`

Last tape (from the left): `a^3 b^5 a^3 0 d^2 a^5 b^5 a^9 0 a^5 0 a^2 b^2 a^12 0 a^5 0 a^2 b^3 a^15 0 a^11 b^2 a^3 0 a^8 0 a^2 b^3 a^3 0 a^8 0 a^2 b^3 0 d^3 a^14 0 a^8 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8 | R B→C | N2 a | at N1: `0 a^*` → `00` | x0 at N2 → x0 + 3 | 8 |
| 2 | 7 | R B→C | N1 d, N0 a | at N0: `∅` → `00` | x0 at N1 → x0 − 1; x1 at N0 → x1 + 1 | 8 |
| 3 | 7 | R E→E | F0 a, N1 d | at F1: `0 a^*` → `∅` | x0 at F0 → x0 + 12; x1 at N1 → x1 + 1 | 2915, 27235, 76899, … |
| 4 | 6 | R E→E | F1 b, N1 d | at F1: `∅` → `0 a^*` | x0 at F1 → x0 − 2; x1 at N1 → x1 + 1; z0 → 11 | 13603, 38435, 562467, … |
| 5 | 5 | R E→E | F0 a, F1 b, F6 a, N1 d | at F4: `a^* 0` → `d^*` | x0 at F0 → x0 − 9; x1 at F1 → x1 + 2; x2 at F6 → x2 − 3; x3 at N1 → x3 + 1; z0 → 2 | 6999, 281431, 1298263, … |
| 6 | 5 | R C→E | N2 d, N1 a | at N0: `00` → `0 a^*` | x0 at N2 → x0 − 1; x1 at N1 → x1 + 3; z0 → 3 | 34 |
| 7 | 4 | R E→E | M a, M b, N1 d | at M: `0 a^* 0` → `b^*` | x0 at M → x0 + 1; x1 at M → x1 − 1; x2 at N1 → x2 + 1; z0 → 2 | 4323, 17507, 829411, … |
| 8 | 4 | R E→E | F5 a, M b, N1 d | at F6: `0 a^*` → `∅` | x0 at F5 → x0 + 6; x1 at M → x1 + 1; x2 at N1 → x2 + 1 | 70263, 324471, 13271671, … |
| 9 | 4 | R E→E | F5 a, F6 b, N1 d | at F4: `d^*` → `a^* 0` | x0 at F5 → x0 − 3; x1 at F6 → x1 + 1; x2 at N1 → x2 + 1; z0 → 2 | 140535, 648951, 26543351, … |
| 10 | 3 | R C→E | N3 a, N1 a | at N0: `00` → `∅` | x0 at N3 → x0 + 6; x1 at N1 → x1 − 2 | 34 |

Accelerated run: too few events (setting 3b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB` and `python3 tools/ruledraft/deepview.py 1RB---_1RC0LF_1RD1RD_1RE1RA_1LF0RC_1LC1LB`.
