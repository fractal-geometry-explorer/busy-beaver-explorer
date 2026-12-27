# Draft rule table: `1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A rewriting system on the left end of a word of blocks a^n, x^n (a = 10, x = 1000) with a slow counter y^K at the right; each sweep turns one x into three a. Basic rules proved in Lean; the nested map not yet found.

**Why a rule table is or is not there yet.** At 10^9 steps the 16789 visits to the tape ends show 229 different kinds of change (42 of them first seen in the second half); the 10 most common cover only 99%. Changes stay near the ends (only 1% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (1 → 107 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 4b) reached about 10^12 steps; between its phase starts there are 32 kinds of change in 32 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 16791 of 16791 visits (from step 1). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 229 in 16789 consecutive same-side pairs; top 5 cover 98%, top 10 99%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.3%.

Words: `a = 10`, `b = 0010`, `c = 101010010`

Last tape (from the left): `a^5188 010 b^4647 a^2028 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 16193 | L C→C | N1 a, N3 b |  | x0 at N1 → x0 + 3; x1 at N3 → x1 − 1 | 46, 58, 70, … |
| 2 | 100 | R B→A | N1 a | at N0: `110` → `11110` | x0 at N1 → x0 − 1 | 8 |
| 3 | 79 | L D→D | N0 a, N2 b |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − x0 | 90, 146, 1026, … |
| 4 | 34 | L C→C | N1 a | at N2: `01000` → `0` | x0 at N1 → x0 + 3 | 46, 58, 70, … |
| 5 | 33 | L F→D | N1 b | at N0: `1` → `00 a^* 010` | x0 at N1 → x0 − 2; z0 → 2 | 22 |
| 6 | 32 | L D→C | N1 a, N3 b | at N0: `00` → `1` | x0 at N1 → x0 + 3; x1 at N3 → x1 − 1 | 33 |
| 7 | 26 | L C→D | N1 b | at N0: `110` → `a^* 010` | x0 at N1 → x0 − 1; z0 → 3 | 14 |
| 8 | 20 | L C→C | N1 a, N4 a | at N2: `010 b^*` → `01000` | x0 at N1 → x0 + 3; x1 at N4 → x1 + 1 | 46, 58, 130, … |
| 9 | 15 | L C→D | none | at N0: `1 a^* 00` → `a^* 0` | z0 → y0 + 2 | 30, 34, 82, … |
| 10 | 14 | L C→C | N1 a | at N2: `0` → `00` | x0 at N1 → x0 + 1 | 54, 106, 250, … |

**Phase level, side L.** 49 phase starts (a change of a kind not seen in the last four), 38 kinds of change between consecutive starts, top 10 cover 42%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8 | L C→C | N3 b, N4 c |  | x0 at N3 → 3/2·x0 + 1; x1 at N4 → x1 + 1 | 4185, 6761, 12017, … |
| 2 | 2 | L C→D | N1 a, N3 b, N4 c | at N0: `1` → `∅` | x0 at N1 → x0 + 3; x1 at N3 → ? (Δ 40..1417); x2 at N4 → x2 + 1 | 47008, 48425884 |
| 3 | 2 | L C→D | N4 a | at N0: `1 a^* 010 b^*` → `a^* 010 b^* a^* 0` | x0 at N4 → 4; z0 → 11; z1 → ? (311..2997); z2 → ? (12..5151) | 282454, 57516274 |
| 4 | 2 | L C→C | N3 b, N4 a, N6 b, N7 c |  | x0 at N3 → ? (Δ -1449..-179); x1 at N4 → ? (Δ -1536..4234); x2 at N6 → ? (Δ 100..1287); x3 at N7 → x3 + 1 | 49277185, 132732129 |
| 5 | 1 | L C→C | N4 a | at N0: `1 a^* 010 b^*` → `110 b^* a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` | x0 at N4 → x0 + 2; z0 → 16; z1 → 2; z2 → 4; z3 → 4; z4 → 4; z5 → 4 | 8098 |
| 6 | 1 | L C→C | F1 a | at N0: `110 b^* a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `1 a^* 010 b^* c^*` | x0 at F1 → x0 − 1; z0 → 8; z1 → 14; z2 → 14 | 3585 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 1223147 macro steps, about 10^12 machine steps, ended by budget. Each token is a run of one 4-cell block. 436 end visits (10^10 to 10^12 steps); 159 kinds of change, top 10 cover 60%.

Blocks: `a = 0100`, `b = 0101`, `c = 1000`, `d = 1010`, `e = 0010`, `f = 1001`, `g = 0001`, `h = 0011`, `i = 1111`, `j = 1110`, `k = 0111`, `l = 1011`, `m = 1101`

Last tape: `e^1 d^118097 a^250561 b^11907 e^390200 d^22897 f^1 b^1 a^1 d^2 b^2 e^1 d^1 f^1 b^1 a^1 d^2 b^2 e^1 d^1 f^1 b^1 a^1 d^2 b^2 e^1 d^1 f^1 b^1 a^1 d^2 b^2 e^1 d^1 f^1 b^1 a^1 d^2 b^2 e^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 107 | L D→D | N1 d, N2 a |  | x0 at N1 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 2 | 68 | L C→C | N0 d, N2 g |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 3 | 24 | L A→A | N0 b, N2 c |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 4 | 24 | L E→E | N1 b, N2 e |  | x0 at N1 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 5 | 14 | L D→D | N0 a | at N0: `∅` → `e^* d^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1 | 18 |
| 6 | 6 | L E→E | N0 d, N1 a |  | x0 at N0 → ? (Δ 3..16509); x1 at N1 → ? (Δ -11006..-2) | 104, 61440, 77127520, … |
| 7 | 6 | L D→D | N0 b, N1 e |  | x0 at N0 → ? (Δ 3..6639); x1 at N1 → ? (Δ -4426..-2) | 80, 128, 63700384, … |
| 8 | 5 | L D→D | N0 b, N2 c |  | x0 at N0 → ? (Δ 3..372603); x1 at N2 → ? (Δ -248402..-2) | 104, 381635480, 370237219352 |

**Phase level, side L.** 33 phase starts, 32 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L C→C | N2 g, N3 b | at N4: `a^* c^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* a^*` → `e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* c^*` | x0 at N2 → x0 + 27333; x1 at N3 → x1 + 586; z0 → 9289; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 2; z6 → 2; z7 → 1; z8 → 1; z9 → 1; … | 4434955440 |
| 2 | 1 | L C→D | none | at N0: `d^* f^* g^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* c^*` → `e^* d^* a^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* a^*` | z0 → 1; z1 → 5; z2 → 5937; z3 → 21546; z4 → 3556; z5 → 13933; z6 → 1; z7 → 1; z8 → 1; z9 → 2; z10 → 2; z11 → 1; … | 2272731520 |
| 3 | 1 | L D→D | N2 a, N3 b | at N4: `e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* a^*` → `a^* c^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* c^*` | x0 at N2 → x0 + 5429; x1 at N3 → x1 + 11455; z0 → 1; z1 → 4890; z2 → 2; z3 → 2; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 2; … | 6850940874 |
| 4 | 1 | L D→C | none | at N0: `e^* d^* a^* b^* a^* c^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* c^*` → `d^* f^* g^* b^* a^* c^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* a^*` | z0 → 5; z1 → 1; z2 → 867; z3 → 10511; z4 → 1; z5 → 30550; z6 → 7337; z7 → 2; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 496157222 |
| 5 | 1 | L C→A | none | at N0: `d^* f^* g^* b^* a^* c^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* a^*` → `b^* a^* c^* d^* a^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^*` | z0 → 1304; z1 → 1; z2 → 26490; z3 → 14291; z4 → 7335; z5 → 2; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 2; … | 3204679636 |
| 6 | 1 | L A→E | none | at N0: `b^* a^* c^* d^* a^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^*` → `f^* b^* e^* d^* f^* g^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^* a^* d^* b^* e^* d^* f^* b^*` | z0 → 1; z1 → 5; z2 → 3715; z3 → 24083; z4 → 1; z5 → 10617; z6 → 11004; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 2278838710 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE` and `python3 tools/ruledraft/deepview.py 1RB1RE_0LC0LF_0LA0LD_1LE1LC_1RA0LB_---0RE`.
