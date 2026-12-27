# Draft rule table: `1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer over the period-3 background 100 whose tape is split by walls 000 into groups of three domains (100)^a (010)^b (001)^c with a ≈ b ≈ c; the group sizes form a staircase that shrinks toward one end, and the walls drift: a counter-like shape with no known rule. Accelerated run: no halt in 8.62e11 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 9880 visits to the tape ends show 6574 different kinds of change (3285 of them first seen in the second half); the 10 most common cover only 33%. A visit often changes the tape far from the end the head came from (66% of visits change a word in the far half; median 1309 words changed, 90th percentile 7163): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 9003 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6) reached about 10^7 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 9882 of 12977 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 6574 in 9880 consecutive same-side pairs; top 5 cover 33%, top 10 33%, kinds seen 3 or more times 34%. Cells not in repeated words: 19.8%.

Words: `a = 101`, `b = 1101`, `c = 1101101101`, `d = 1`

Last tape (from the left): `d^3 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 d^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2965 | L A→A | none | at M: `∅` → `0 d^*` | z0 → 2 | 47, 59, 71, … |
| 2 | 69 | L A→A | M d | at M: `00` → `0 d^* 0` | x0 at M → x0 + 1; z0 → 2 | 41, 89, 149, … |
| 3 | 66 | L A→A | M c | at M: `d^* 0 d^* 00` → `∅` | x0 at M → x0 + 1 | 77, 137, 185, … |
| 4 | 66 | L A→A | M a | at M: `c^*` → `d^* 0 d^* 0 d^* 0 d^* 0 d^* 00 d^* 0 b^*` | x0 at M → x0 + 2; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 2; z6 → 2 | 87, 147, 195, … |
| 5 | 66 | L A→A | M b | at M: `00` → `0` | x0 at M → x0 + 1 | 125, 185, 233, … |
| 6 | 5 | R D→D | none | at N1: `0010010010 d^*` → `00100100 d^* 0010` | z0 → 2 | 16 |
| 7 | 5 | R E→D | none | at N0: `00100100100100100100100` → `001001001001001001010010` |  | 15 |
| 8 | 5 | R D→B | none | at N0: `001001001001001001010010` → `001001001001001000010010` |  | 12 |
| 9 | 5 | R B→B | none | at N0: `001001001001001000010010` → `0010010010010010100100 d^*` | z0 → 2 | 14 |
| 10 | 5 | R B→B | none | at N1: `0010010010010010100100` → `00100100100101001001000` |  | 37 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 2004661 macro steps, about 10^7 machine steps, ended by budget. Each token is a run of one 6-cell block. 213 end visits (10^6 to 10^7 steps); 76 kinds of change, top 10 cover 53%.

Blocks: `a = 101101`, `b = 101100`, `c = 110110`, `d = 110111`, `e = 011011`, `f = 011101`, `g = 101110`, `h = 111011`, `i = 100000`, `j = 100110`, `k = 100111`, `l = 101111`, `m = 011001`, `n = 001101`, `o = 001110`, `p = 011110`, `q = 100100`, `r = 101001`, `s = 001001`, `t = 001000`, `u = 100010`, `v = 010010`, `w = 100011`, `x = 101000`, `y = 110100`, `z = 110011`

Last tape: `c^132 d^1 a^26 g^1 c^26 h^1 e^28 a^22 g^1 c^23 h^1 e^22 a^23 g^1 c^23 h^1 e^23 a^23 g^1 c^23 h^1 e^23 a^22 g^1 c^21 h^1 e^21 a^21 g^1 c^21 h^1 e^21 a^22 g^1 c^20 h^1 e^20 a^20 g^1 c^20 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 24 | R D→B | none | at N0: `u^*` → `w^*` | z0 → 1 | 2 |
| 2 | 12 | L B→B | N0 a | at N1: `g^*` → `b^*` | x0 at N0 → x0 + 1; z0 → 1 | 1190, 1382, 1478, … |
| 3 | 12 | L C→C | N0 e | at N1: `f^*` → `m^*` | x0 at N0 → x0 + 1; z0 → 1 | 1310, 1502, 1598, … |
| 4 | 12 | L A→A | N0 c | at N1: `d^*` → `∅` | x0 at N0 → x0 + 2 | 1478, 1574, 1670, … |
| 5 | 12 | L A→A | N0 c | at N1: `z^*` → `d^*` | x0 at N0 → x0 + 1; z0 → 1 | 1540, 1636, 1732, … |
| 6 | 8 | L B→B | N0 a | at N1: `b^* c^*` → `j^*` | x0 at N0 → x0 + 2; z0 → 1 | 1124, 1412, 1724, … |
| 7 | 8 | L B→B | N0 a | at N1: `j^*` → `g^*` | x0 at N0 → x0 + 1; z0 → 1 | 1156, 1444, 1756, … |
| 8 | 8 | L C→C | N0 e | at N1: `m^* a^*` → `n^*` | x0 at N0 → x0 + 2; z0 → 1 | 1244, 1532, 1940, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---` and `python3 tools/ruledraft/deepview.py 1RB0LC_1LA0RD_1LB1LF_0LA0RE_1RD0RA_1LD---`.
