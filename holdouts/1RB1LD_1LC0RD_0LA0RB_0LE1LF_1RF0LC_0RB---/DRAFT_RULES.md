# Draft rule table: `1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F03. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Open. No halt in 10^11 steps. The tape is a mixed-radix counter of words: between two left-end extensions the head crosses each 110 word three times as often as the word on its left and each binary word (10, 1000) half as often, with factors 5/2, 3/10, 3/5 at block junctions; the left end grows when its ternary block overflows. The rule for the junctions is not found.

**Why a rule table is or is not there yet.** At 10^9 steps the 92 visits to the tape ends show 91 different kinds of change (46 of them first seen in the second half); the 10 most common cover only 12%. A visit often changes the tape far from the end the head came from (90% of visits change a word in the far half; median 17 words changed, 90th percentile 33): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 48 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 5b, about 10^6 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 94 of 94 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 91 in 92 consecutive same-side pairs; top 5 cover 6%, top 10 12%, kinds seen 3 or more times 0%. Cells not in repeated words: 14.1%.

Words: `a = 01`, `b = 1000`, `c = 101`, `d = 0`, `e = 0101010`, `f = 1010101`, `g = 01000101`, `h = 01010101010`, `i = 01011000101`, `j = 010`

Last tape (from the left): `1 a^2 c^14 a^3 d^3 1 a^5 1011 d^3 1 a^2 d^3 1011 d^3 1 a^2 d^3 1 a^3 1 d^3 1 a^3 b^2 c^2 a^3 d^3 1 a^5 1 a^4 d^3 1 a^8 d^3 1 d^3 1 a^2 d^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | L A→E | none | at N1: `d^* 1011` → `a^* 1` | z0 → 4 | 12 |
| 2 | 1 | R B→B | none | at N0: `10` → `1 a^*` | z0 → 2 | 16 |
| 3 | 1 | L C→A | none | at N0: `11` → `1 d^* 101` | z0 → 3 | 25 |
| 4 | 1 | L A→E | none | at N1: `d^* 101` → `a^*` | z0 → 4 | 12 |
| 5 | 1 | R B→B | none | at N0: `∅` → `j^* 1` | z0 → 2 | 56 |
| 6 | 1 | L E→A | none | at N1: `a^*` → `d^* 1011 d^* 101` | z0 → 3; z1 → 3 | 61 |
| 7 | 1 | R B→B | N0 a | at N1: `1` → `c^*` | x0 at N0 → x0 + 1; z0 → 2 | 98 |
| 8 | 1 | L E→A | none | at N1: `a^* 1 d^* 101` → `d^* c^* a^*` | z0 → 3; z1 → 3; z2 → 4 | 159 |
| 9 | 1 | L A→E | N2 c | at N1: `d^*` → `a^*` | x0 at N2 → x0 − 1; z0 → 4 | 12 |
| 10 | 1 | R B→B | N0 a | at N1: `c^*` → `1 j^* 1` | x0 at N0 → x0 + 1; z0 → 3 | 176 |

Accelerated run: too few events (setting 5b, 10^6 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---` and `python3 tools/ruledraft/deepview.py 1RB1LD_1LC0RD_0LA0RB_0LE1LF_1RF0LC_0RB---`.
