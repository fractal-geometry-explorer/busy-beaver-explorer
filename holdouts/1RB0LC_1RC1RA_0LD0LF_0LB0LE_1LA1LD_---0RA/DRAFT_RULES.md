# Draft rule table: `1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A left bouncer over a 10 background carries a solid block of 1s that grows, splits and re-forms at irregular times (the staircase in the space-time diagram); the slow right end is a periodic 1111 0 1 0 1 0 pattern; open.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 193 different kinds of change (23 of them first seen in the second half); the 10 most common cover only 99%. Changes stay near the ends (only 1% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (38 → 121 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 4b) reached about 10^19 steps; between its phase starts there are 103 kinds of change in 123 phases, and 11 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20445 visits (from step 260264). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 193 in 19998 consecutive same-side pairs; top 5 cover 98%, top 10 99%, kinds seen 3 or more times 99%. Cells not in repeated words: 0.3%.

Words: `a = 10`, `b = 0010`, `c = 101010010`

Last tape (from the left): `a^6878 010 b^6162 a^975 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 0 a^4 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19380 | L D→D | N1 a, N3 b |  | x0 at N1 → x0 + 3; x1 at N3 → x1 − 1 | 46, 58, 70, … |
| 2 | 134 | L E→E | N0 a, N2 b |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − x0 | 146, 1026, 1966, … |
| 3 | 84 | R C→B | N1 a | at N0: `110` → `11110` | x0 at N1 → x0 − 1 | 8 |
| 4 | 38 | L D→D | N1 a | at N2: `01000` → `0` | x0 at N1 → x0 + 3 | 46, 58, 94, … |
| 5 | 36 | L D→D | N1 a, N4 a | at N2: `010 b^*` → `01000` | x0 at N1 → x0 + 3; x1 at N4 → x1 + 1 | 46, 82, 106, … |
| 6 | 36 | L F→E | N1 b | at N0: `1` → `00 a^* 010` | x0 at N1 → x0 − 2; z0 → 2 | 22 |
| 7 | 34 | L E→D | N1 a, N3 b | at N0: `00` → `1` | x0 at N1 → x0 + 3; x1 at N3 → x1 − 1 | 33 |
| 8 | 34 | L D→E | N1 b | at N0: `110` → `a^* 010` | x0 at N1 → x0 − 1; z0 → 3 | 14 |
| 9 | 11 | L D→E | N2 b | at N0: `1 a^*` → `a^* 010` | x0 at N2 → x0 − 1; z0 → y0 + 2 | 118, 250, 418, … |
| 10 | 10 | L D→E | N3 a, N5 b | at N0: `1 a^* 0` → `∅` | x0 at N3 → 3·x0 + y0 + 2; x1 at N5 → x1 − x0 | 39162, 42518, 48782, … |

**Phase level, side L.** 65 phase starts (a change of a kind not seen in the last four), 43 kinds of change between consecutive starts, top 10 cover 48%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7 | L D→D | N3 b, N4 a, N6 b, N7 c |  | x0 at N3 → ? (Δ -639..793); x1 at N4 → ? (Δ -1416..3991); x2 at N6 → by x2 mod 2: x2≡0: 3/2·x2, x2≡1: 3/2·x2 − 9/2; x3 at N7 → x3 + 1 | 529129, 572875, 791851, … |
| 2 | 6 | L D→D | N3 b, N4 a, F1 a | at F0: `∅` → `a^* 0` | x0 at N3 → ? (Δ -134..534); x1 at N4 → ? (Δ -870..597); x2 at F1 → x2 + 1; z0 → 3 | 118261, 185765, 291473, … |
| 3 | 5 | L E→D | N0 a, N2 b, N3 a, N5 b | at N0: `∅` → `1` | x0 at N0 → x0 + 5; x1 at N2 → ? (Δ -1208..-1); x2 at N3 → ? (Δ 54..4488); x3 at N5 → ? (Δ -1314..-24) | 14331, 29919, 102813, … |
| 4 | 4 | L D→E | N1 a, N3 b, N4 a, N6 b, N7 c | at N0: `1` → `∅` | x0 at N1 → ? (Δ -5..3); x1 at N3 → ? (Δ -36..1175); x2 at N4 → ? (Δ -3012..138); x3 at N6 → ? (Δ 54..531); x4 at N7 → x4 + 1 | 694076, 7394386, 9813464, … |
| 5 | 2 | L E→E | N0 a, N2 b, N3 a, N5 b |  | x0 at N0 → 3; x1 at N2 → ? (Δ -233..-225); x2 at N3 → ? (Δ 597..1379); x3 at N5 → ? (Δ -448..-42) | 413136, 1457358 |
| 6 | 2 | L D→E | N4 a | at N0: `1 a^* 010 b^*` → `a^* 010 b^* a^* 0` | x0 at N4 → 4; z0 → 11; z1 → ? (282..929); z2 → ? (2136..4377) | 7553686, 15589418 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 829215 macro steps, about 10^19 machine steps, ended by budget. Each token is a run of one 4-cell block. 1831 end visits (10^10 to 10^19 steps); 447 kinds of change, top 10 cover 70%.

Blocks: `a = 0100`, `b = 0101`, `c = 0010`, `d = 1010`, `e = 1001`, `f = 0001`, `g = 1110`, `h = 1011`, `i = 1111`, `j = 1101`, `k = 0111`, `l = 1000`, `m = 0011`

Last tape: `b^39365 a^1 l^21605789 d^193344894 a^307742047 b^234159776 c^228609595 d^1 e^1 b^1 a^1 d^2 b^2 c^1 d^1 e^1 b^1 a^1 d^2 b^2 c^1 d^1 e^1 b^1 a^1 d^2 b^2 c^1 d^1 e^1 b^1 a^1 d^2 b^2 c^1 d^1 e^1 b^1 a^1 d^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 329 | L B→B | N0 b, N2 l |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 1366, … |
| 2 | 282 | L A→A | N1 b, N2 c |  | x0 at N1 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 3 | 278 | L E→E | N1 d, N2 a |  | x0 at N1 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 4 | 259 | L D→D | N0 d, N2 f |  | x0 at N0 → 3·x0 + 2; x1 at N2 → x1 − 2·x0 − 1 | 146, 1026, 8274, … |
| 5 | 33 | L A→A | none | at N0: `d^*` → `e^* b^*` | z0 → 1; z1 → y0 | 18, 34226, 298682, … |
| 6 | 29 | L E→E | N0 a | at N0: `∅` → `c^* d^*` | x0 at N0 → x0 − 1; z0 → 1; z1 → 1 | 18 |
| 7 | 24 | L E→E | N0 b, N1 c |  | x0 at N0 → ? (Δ 3..138060321); x1 at N1 → ? (Δ -92040214..-2) | 80, 128, 1360, … |
| 8 | 15 | L A→A | N0 d | at N2: `f^*` → `∅` | x0 at N0 → x0 + 3/2·y0 | 104832, 585280, 392138640, … |

**Phase level, side L.** 124 phase starts, 103 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | L B→A | N3 d, N4 a | at N0: `b^* a^* l^*` → `e^* b^* c^*` | x0 at N3 → ? (Δ 5224..653563276); x1 at N4 → x1 − 2·x0; z0 → 1; z1 → 5; z2 → ? (85..98654549) | 58984392, 267030018570, 3207885045596, … |
| 2 | 5 | L E→D | N3 b, N5 l | at N0: `c^* d^* a^*` → `d^* e^* f^*` | x0 at N3 → ? (Δ 2075..521615249); x1 at N5 → x1 − 2·x0 − 1; z0 → 5; z1 → 1; z2 → ? (60..29259420) | 8969322, 49431692, 1528467686, … |
| 3 | 4 | L B→A | N3 d, N5 f | at N0: `b^* a^* l^*` → `e^* b^* c^*` | x0 at N3 → ? (Δ 2165..36909949); x1 at N5 → x1 − 2·x0 − 1; z0 → 1; z1 → 5; z2 → ? (71..16627473) | 10026370, 2805780976, 3299206472, … |
| 4 | 4 | L D→E | N3 b, N5 l | at N0: `d^* e^* f^*` → `c^* d^* a^*` | x0 at N3 → ? (Δ 13898..22700594); x1 at N5 → x1 − 2·x0 − 2; z0 → 1; z1 → 5; z2 → ? (75..106537) | 506502126, 409192462720, 29860033408908, … |
| 5 | 3 | L A→B | N3 d, N5 f | at N0: `e^* b^* c^*` → `b^* a^* l^*` | x0 at N3 → ? (Δ 200138..31738736); x1 at N5 → ? (Δ -30277470..-58608); z0 → 5; z1 → 1; z2 → ? (35371..2701553) | 217475960730, 5135825208172, ~1e15 |
| 6 | 2 | L D→E | N3 b, N4 c | at N0: `d^* e^* f^*` → `c^* d^* a^*` | x0 at N3 → ? (Δ 4110..28046); x1 at N4 → ? (Δ -22797..-3523); z0 → 1; z1 → 5; z2 → ? (286..2620) | 76207042, 3249849242 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA` and `python3 tools/ruledraft/deepview.py 1RB0LC_1RC1RA_0LD0LF_0LB0LE_1LA1LD_---0RA`.
