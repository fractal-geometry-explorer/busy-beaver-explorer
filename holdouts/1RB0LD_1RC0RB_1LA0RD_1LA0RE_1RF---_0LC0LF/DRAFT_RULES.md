# Draft rule table: `1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F02. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A binary counter (digits 1100/1110) left of a fixed cell (A on cell 22) gets 1 at every visit, while each visit crosses a fixed word to a hierarchical counter on the right; 31 rules proved cover 44.7% of the events; D never meets 11 (every halt passes through it, from the table) in 3·10^9 steps. Accelerated run: no halt in 2.37e10 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 99 visits to the tape ends show 81 different kinds of change (35 of them first seen in the second half); the 10 most common cover only 28%. A visit often changes the tape far from the end the head came from (92% of visits change a word in the far half; median 12 words changed, 90th percentile 37): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 66 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 4b, about 10^7 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 101 of 101 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 81 in 99 consecutive same-side pairs; top 5 cover 21%, top 10 28%, kinds seen 3 or more times 21%. Cells not in repeated words: 8.6%.

Words: `a = 110`, `b = 0110011`, `c = 10`, `d = 0110`, `e = 1011`, `f = 0`, `g = 1`, `h = 01100111`, `i = 010`, `j = 0101010`

Last tape (from the left): `10 g^2 f^2 g^3 0 g^3 0 g^3 d^3 0 g^3 0 g^3 d^3 0 g^3 h^2 d^5 g^2 f^2 a^2 0 a^2 0 a^2 0 a^2 0 g^2 0 g^3 0 a^4 0 a^2 0 a^2 0 g^3 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9 | R C→C | N1 a | at F0: `1 d^*` → `10 g^* f^* g^*` | x0 at N1 → x0 + 1; z0 → 2; z1 → 2; z2 → 3 | 24451, 40931, 343331, … |
| 2 | 3 | R D→B | N1 a | at N0: `101` → `1` | x0 at N1 → x0 + 2 | 20 |
| 3 | 3 | R C→C | F1 d, N1 a | at F4: `∅` → `0 g^*` | x0 at F1 → x0 − 1; x1 at N1 → x1 + 1; z0 → 3 | 1447011, 4096131, 58371971 |
| 4 | 3 | R C→C | F1 d, F5 g, N1 a | at F6: `∅` → `f^* g^* 0 g^*` | x0 at F1 → x0 − 2; x1 at F5 → x1 − 1; x2 at N1 → x2 + 1; z0 → 2; z1 → 3; z2 → 3 | 9996771, 18393731, 31828451 |
| 5 | 3 | R C→C | N1 a | at F0: `10 g^* f^* g^* 0 g^* 0 g^*` → `e^*` | x0 at N1 → x0 + 1; z0 → 4 | 39987171, 73575011, 127313891 |
| 6 | 2 | R D→B | none | at N0: `0101` → `0 a^* 1` | z0 → 2 | 20 |
| 7 | 2 | R C→C | N1 a | at F0: `10 g^* f^* g^* 0 g^* 0 g^* 0 g^* d^* 0` → `e^* f^* g^* f^*` | x0 at N1 → x0 + 1; z0 → 6; z1 → 2; z2 → 2; z3 → 2 | 11331, 48931 |
| 8 | 1 | R B→B | none | at N0: `∅` → `g^* f^*` | z0 → 2; z1 → 3 | 25 |
| 9 | 1 | L D→A | none | at N0: `101` → `g^* 0 c^* f^* 1` | z0 → 2; z1 → 2; z2 → 3 | 60 |
| 10 | 1 | L A→A | N2 c | at N3: `f^* 1` → `0101` | x0 at N2 → x0 + 1 | 48 |

Accelerated run: too few events (setting 4b, 10^7 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF` and `python3 tools/ruledraft/deepview.py 1RB0LD_1RC0RB_1LA0RD_1LA0RE_1RF---_0LC0LF`.
