# Draft rule table: `1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F11. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer whose tape, after a rightward sweep, is a sequence of pairs 1^a 0 (01)^b; the leftward sweep turns each (01)^b into a block of 2b ones, so the two numbers of a pair trade places every round trip, and the list evolves like a cellular automaton; halting needs B to land on two 0s from the right, never seen.

**Why a rule table is or is not there yet.** At 10^9 steps the 15155 visits to the tape ends show 7655 different kinds of change (3776 of them first seen in the second half); the 10 most common cover only 47%. A visit often changes the tape far from the end the head came from (48% of visits change a word in the far half; median 9 words changed, 90th percentile 2691): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 3410 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 15157 of 15157 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 7655 in 15155 consecutive same-side pairs; top 5 cover 45%, top 10 47%, kinds seen 3 or more times 50%. Cells not in repeated words: 3.7%.

Words: `a = 01`, `b = 1`, `c = 1110`, `d = 01010111`, `e = 11100101`, `f = 010101011110`, `g = 111111101010`

Last tape (from the left): `b^2 0 b^3 0 b^13 0 c^2 b^15 a^3 b^8 0 b^3 0 b^13 0 b^7 a^3 b^4 0 c^4 b^25 a^3 b^2 0 b^15 0 c^2 b^17 0 b^9 0 c^2 b^17 a^3 b^2 0 b^3 0 b^19 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2562 | R A→A | none | at N0: `00100` → `10 a^*` | z0 → 2 | 15 |
| 2 | 2075 | R B→A | N3 b | at N0: `0` → `∅` | x0 at N3 → x0 + 1 | 14, 26, 38, … |
| 3 | 1104 | R A→A | N3 b, N1 a | at N0: `00` → `∅` | x0 at N3 → x0 + 1; x1 at N1 → x1 + 1 | 33, 45, 57, … |
| 4 | 557 | R A→A | N5 b, N3 a | at N2: `b^* 0 a^*` → `00100` | x0 at N5 → x0 − 2·y0 + 12; x1 at N3 → x1 − 3·y0 + 13 | 214, 262, 310, … |
| 5 | 553 | R A→A | N5 b, N3 a, N2 b, N0 a | at N0: `∅` → `00` | x0 at N5 → x0 + 4; x1 at N3 → x1 + 1; x2 at N2 → x2 − 4; x3 at N0 → x3 − 1 | 254, 302, 350, … |
| 6 | 169 | R A→A | N5 b, N3 a, N2 b, N0 a | at N0: `∅` → `00100` | x0 at N5 → x0 + 4; x1 at N3 → x1 + 1; x2 at N2 → ? (Δ -5..-3); x3 at N0 → ? (Δ -3..-2) | 266, 362, 366, … |
| 7 | 45 | R A→A | N5 b, N3 a, N2 b, N0 a | at N0: `∅` → `b^* 0 a^* 00` | x0 at N5 → x0 + 4; x1 at N3 → x1 + 1; x2 at N2 → 3; x3 at N0 → 2; z0 → ? (8..12); z1 → ? (10..12) | 550, 598, 670, … |
| 8 | 41 | R A→A | M b, N6 a, N5 b, N3 a | at N2: `b^* 0 a^*` → `00100` | x0 at M → x0 + 8; x1 at N6 → x1 + 6; x2 at N5 → ? (Δ 2..6); x3 at N3 → ? (Δ 2..4) | 652, 748, 844, … |
| 9 | 29 | R A→A | M b, N6 a, N3 a, N2 b, N0 a | at N0: `∅` → `00100` | x0 at M → x0 + 1/3·x3 + 2/3; x1 at N6 → x1 + 5/12·x3 − 19/6; x2 at N3 → ? (Δ -2..1); x3 at N2 → ? (Δ -9..-7); x4 at N0 → ? (Δ -5..-2) | 616, 800, 848, … |
| 10 | 24 | R A→B | none | at N7: `10 a^* b^* 0 a^* b^* 0 a^*` → `b^* 0 a^* b^* 0 a^* 0` | z0 → 9; z1 → 8; z2 → 11; z3 → 8 | 796 |

**Phase level, side R.** 148 phase starts (a change of a kind not seen in the last four), 147 kinds of change between consecutive starts, top 10 cover 7%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→B | F2 a, N6 b, N4 a | at F3: `b^* 0 a^* b^* 0 a^* b^* 0 a^* e^*` → `e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^*` | x0 at F2 → x0 − 3; x1 at N6 → x1 + 4; x2 at N4 → x2 + 2; z0 → 2; z1 → 11; z2 → 10; z3 → 3; z4 → 2; z5 → 15; z6 → 14; z7 → 9; z8 → 7; … | 77951 |
| 2 | 1 | R B→B | F0 b, F2 a, M b, M a, M b, M a, M b, M a, M a, N6 b, N4 a | at F3: `e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^*` → `b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^*` | x0 at F0 → x0 + 8; x1 at F2 → x1 + 5; x2 at M → x2 + 20; x3 at M → x3 + 14; x4 at M → x4 − 14; x5 at M → x5 − 20; x6 at M → x6 − 2; x7 at M → x7 + 4; x8 at M → x8 − 5; x9 at N6 → x9 − 4; x10 at N4 → x10 − 2; z0 → 3; … | 5667 |
| 3 | 1 | R B→B | many F a, many F b, many M a, many M b, many N a, many N b | at M: `e^*` → `b^* 0 a^* b^* 0 a^* e^* a^* 10 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* 10 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^*` | z0 → 15; z1 → 8; z2 → 5; z3 → 6; z4 → 2; z5 → 2; z6 → 4; z7 → 3; z8 → 2; z9 → 15; z10 → 9; z11 → 3 | 1015007 |
| 4 | 1 | R B→B | many F a, many F b, many M a, many M b, many N a | at F3: `b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* a^* 10 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* 10 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^*` → `e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* b^* 0 a^* e^*` | z0 → 2; z1 → 15; z2 → 14; z3 → 3; z4 → 4; z5 → 15; z6 → 9; z7 → 27; z8 → 23; z9 → 17; z10 → 9; z11 → 9 | 276295 |
| 5 | 1 | R B→B | F0 b, F2 a, M b, M a, M b, M a, M b, N7 a, N6 b, N3 b, N1 a | at F3: `e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* b^* 0 a^* e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^*` → `b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* 10 a^* b^* 0 a^* e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^*` | x0 at F0 → x0 + 2; x1 at F2 → x1 + 2; x2 at M → x2 + 26; x3 at M → x3 + 15; x4 at M → x4 + 6; x5 at M → x5 − 6; x6 at M → x6 + 8; x7 at N7 → x7 + 6; x8 at N6 → x8 − 4; x9 at N3 → x9 − 8; x10 at N1 → x10 − 7; z0 → 15; … | 758229 |
| 6 | 1 | R B→B | many F a, many F b, many M a, many M b, many N a | at M: `b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* 10 a^* b^* 0 a^* e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^*` → `e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* e^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* b^* 0 a^* 10 a^* e^* b^* 0 a^*` | z0 → 2; z1 → 11; z2 → 12; z3 → 3; z4 → 4; z5 → 7; z6 → 6; z7 → 3; z8 → 4; z9 → 13; z10 → 8; z11 → 3 | 25979 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 803759 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 2-cell block. 1122 end visits (10^5 to 10^6 steps); 531 kinds of change, top 10 cover 52%.

Blocks: `a = 11`, `b = 10`, `c = 00`, `d = 01`

Last tape: `d^1 a^5 b^1 d^13 a^3 b^1 d^8 a^7 b^1 d^14 a^1 b^1 d^4 a^1 b^1 d^2 a^6 b^1 d^13 a^1 b^1 d^2 a^4 b^1 d^8 a^6 b^1 d^11 a^1 b^1 d^2 a^18 b^1 d^24 a^1 b^1 d^7 a^1 b^1 d^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 198 | R A→E | none | at N1: `c^* b^*` → `b^* d^*` | z0 → 1; z1 → y1 + 1 | 16, 40, 46, … |
| 2 | 89 | R B→B | N1 b, N0 d | at N0: `∅` → `a^* c^* b^*` | x0 at N1 → x0 − 1; x1 at N0 → x1 − 1; z0 → 1; z1 → 1; z2 → 1 | 18 |
| 3 | 76 | R B→B | N2 a, N1 b, N0 d | at N1: `∅` → `c^*` | x0 at N2 → x0 + 1; x1 at N1 → x2 − 1; x2 at N0 → 1; z0 → 1 | 42, 48, 54, … |
| 4 | 63 | L F→A | N0 d | at N0: `∅` → `a^*` | x0 at N0 → x0 + 1; z0 → 1 | 14 |
| 5 | 59 | L A→A | N0 a, N1 d |  | x0 at N0 → x0 − 1; x1 at N1 → x1 + 2 | 10 |
| 6 | 23 | R E→B | N5 a, N3 b, N2 a |  | x0 at N5 → x0 + 2; x1 at N3 → x1 + 1; x2 at N2 → x2 − 2 | 254, 302, 398, … |
| 7 | 22 | R E→B | N5 a, N3 b | at N2: `a^* b^*` → `∅` | x0 at N5 → x0 + 2; x1 at N3 → x1 + 2 | 214, 262, 310, … |
| 8 | 18 | R B→A | N6 a, N4 d, N3 a | at N0: `d^*` → `∅` | x0 at N6 → x0 + 2; x1 at N4 → x1 + 1; x2 at N3 → x2 − 2 | 250, 346, 418, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB` and `python3 tools/ruledraft/deepview.py 1RB1RE_1LC0RA_---1LD_1LA0LF_0LB0LC_1RB0LB`.
