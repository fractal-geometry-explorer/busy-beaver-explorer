# Draft rule table: `1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Activity happens at the right end, where a block 1^u is converted into 10 pairs and back; each epoch leaves a record of blocks behind, so the tape is a growing stack of frozen records with a working counter on top.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 18 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^70 steps; between its phase starts there are 34 kinds of change in 58 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 63699 visits (from step 656966228). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 18 in 19999 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 1`, `b = 10`

Last tape (from the left): `a^8 0 b^6 0 a^25 0 b^2 0 a^7 0 b^3 0 a^3 0 b^9 0 a^7 00 b^6 0 a^5 0 b^4 0 a^5 0 b^2 0 b^7 0 a^15 0 b^2 0 a^33 0 b^3 0 a^7 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 10775 | R D→D | N5 a, N3 b, N1 b |  | x0 at N5 → x0 − 4; x1 at N3 → x1 + 2; x2 at N1 → x2 + 1 | 118, 138, 158, … |
| 2 | 9099 | R D→D | N3 a, N1 b |  | x0 at N3 → x0 − 2; x1 at N1 → x1 + 2 | 350, 358, 366, … |
| 3 | 15 | R C→F | N0 a | at N0: `∅` → `0 b^* 1` | x0 at N0 → x0 − 3; z0 → 2 | 19 |
| 4 | 15 | R F→D | N3 a, N1 b | at N0: `1` → `0101` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2 | 39 |
| 5 | 15 | R D→D | N3 a, N1 b | at N0: `0101` → `0100 a^*` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2; z0 → 2 | 58 |
| 6 | 15 | R D→D | N4 a, N2 b | at N1: `0100` → `010010` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2 | 78 |
| 7 | 15 | R D→D | N4 a, N2 b | at N1: `010010` → `0100 b^*` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2; z0 → 2 | 98 |
| 8 | 8 | R D→C | N7 a, N5 b, N0 a | at N3: `a^* 00 b^*` → `b^* 0` | x0 at N7 → x0 − 8; x1 at N5 → x1 + 4; x2 at N0 → 1/2·x0 − 3/2; z0 → 4 | 1156, 1384, 2170, … |
| 9 | 7 | R D→D | N3 b, N1 b | at N5: `a^* 0` → `∅` | x0 at N3 → x0 + 3; x1 at N1 → x1 + 1 | 1638, 2018, 4098, … |
| 10 | 7 | R D→D | N1 b | at N3: `a^* 0` → `∅` | x0 at N1 → x0 + 3 | 1638, 2018, 5038, … |

**Phase level, side R.** 22 phase starts (a change of a kind not seen in the last four), 8 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | R D→D | M a, M b, N1 b | at N7: `b^* 0 a^* 0 b^* 0100` → `a^* 0 b^* 0 a^* 0` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N1 → 1/4·y1 + 39/4; z0 → ? (3..7); z1 → 2; z2 → y1 + 18 | 69954, 105408, 997026, … |
| 2 | 4 | R D→D | M a, M b, N5 a | at N7: `∅` → `a^* 0 b^* 0 a^* 0 b^* 0` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N5 → 1/2·x2 − 33/2; z0 → 3; z1 → 2; z2 → 1/2·x0 − 25/2; z3 → 8 | 284232, 1139372, 4563312, … |
| 3 | 4 | R D→D | M a, M b, N5 b, N3 a, N1 b | at N0: `∅` → `0100 b^*` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at N5 → x2 + 1; x3 at N3 → 5/2·x3 − 21/2; x4 at N1 → 12; z0 → 3 | 163700, 247566, 2373732, … |
| 4 | 2 | R D→D | M a, M b, M a, N5 a, N3 b | at N2: `∅` → `0 b^* 0 a^* 0 b^*` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at M → x2 + 2; x3 at N5 → x3 + 6; x4 at N3 → x4 − 4; z0 → 4; z1 → ? (381..1541); z2 → 12 | 426794, 6186194 |
| 5 | 2 | R D→D | M a, M b, M a, N5 a, N3 b | at N2: `0100 b^*` → `∅` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at M → x2 + 2; x3 at N5 → x3 + 16; x4 at N3 → ? (Δ 244..969) | 643936, 9580286 |
| 6 | 2 | R D→D | N1 b | at N7: `a^* 0 b^* 0 a^* 0` → `b^* 0 a^* 0 b^* 0100` | x0 at N1 → 3; z0 → 6; z1 → ? (2499..9749); z2 → 12 | 1530052, 22930602 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 100625 macro steps, about 10^70 machine steps, ended by budget. Each token is a run of one 4-cell block. 1900 end visits (10^31 to 10^70 steps); 85 kinds of change, top 10 cover 60%.

Blocks: `a = 0011`, `b = 1111`, `c = 1101`, `d = 0101`, `e = 0100`, `f = 1010`, `g = 1001`, `h = 0111`, `i = 0010`, `j = 1110`

Last tape: `a^1 b^1 c^1 d^2 e^1 b^6 f^1 g^1 b^1 c^1 d^1 a^1 f^5 h^1 b^1 i^1 f^2 g^1 b^1 d^2 a^1 j^1 f^1 d^3 e^1 b^3 j^1 f^1 h^1 b^7 c^1 d^1 a^1 b^1 f^2 h^1 b^103 d^9 a^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 208 | R C→D | N0 b | at N0: `∅` → `d^* i^* d^*` | x0 at N0 → x0 − 3; z0 → 3; z1 → 1; z2 → 1 | 114 |
| 2 | 188 | R B→D | N2 b | at N0: `e^*` → `d^* e^* g^*` | x0 at N2 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 40 |
| 3 | 188 | R D→D | N4 b, N2 d | at N0: `∅` → `d^*` | x0 at N4 → x0 − 2; x1 at N2 → x1 + 2; z0 → 1 | 136 |
| 4 | 112 | R D→D | N2 d, N0 d | at N3: `b^*` → `∅` | x0 at N2 → ? (Δ 3647273630006..~1e34); x1 at N0 → ? (Δ 1823636815003..~1e34) | ~1e26, ~1e26, ~1e27, … |
| 5 | 102 | R D→D | N3 b, N2 d, N0 d |  | x0 at N3 → ? (Δ −~1e34..-2); x1 at N2 → ? (Δ 2..~1e34); x2 at N0 → ? (Δ 1..~1e33) | 176, 256, ~1e26, … |
| 6 | 97 | R D→D | N3 d, N0 d | at N5: `b^*` → `∅` | x0 at N3 → ? (Δ 13913244743368..~1e34); x1 at N0 → ? (Δ 6956622371684..~1e33) | ~1e27, ~1e27, ~1e27, … |
| 7 | 94 | R D→D | N5 b, N3 d, N0 d |  | x0 at N5 → ? (Δ −~1e34..-2); x1 at N3 → ? (Δ 2..~1e34); x2 at N0 → ? (Δ 1..~1e34) | 216, 296, ~1e27, … |
| 8 | 51 | R D→D | N0 d | at N2: `h^* c^*` → `∅` | x0 at N0 → x0 + 3 | 556529789734908, 802043953176028, ~1e15, … |

**Phase level, side R.** 59 phase starts, 34 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9 | R C→C | N5 b, N4 d, N0 b | at N3: `a^* f^* h^*` → `i^* f^* g^*` | x0 at N5 → x0 − 1; x1 at N4 → x1 + 1; x2 at N0 → 5/2·x2 + 1/2; z0 → 1; z1 → 2; z2 → 1 | ~1e27, ~1e29, ~1e35, … |
| 2 | 6 | R C→C | N5 b, N4 d, N0 b | at N3: `i^*` → `a^*` | x0 at N5 → x0 − 1; x1 at N4 → x1 + 1; x2 at N0 → 5/2·x2 + 1/2; z0 → 1 | ~1e30, ~1e36, ~1e41, … |
| 3 | 6 | R C→C | N5 b, N4 d, N0 b | at N3: `i^* f^* g^*` → `a^* f^* h^*` | x0 at N5 → x0 − 2; x1 at N4 → x1 + 2; x2 at N0 → 5/2·x2 − 1/2; z0 → 1; z1 → 2; z2 → 1 | ~1e35, ~1e36, ~1e41, … |
| 4 | 2 | R C→C | N5 b, N4 d, N0 b | at N3: `i^* f^* g^*` → `a^* j^* f^* g^* b^* c^* d^* e^* j^* f^* h^* b^* d^* a^* f^* h^*` | x0 at N5 → x0 − 3; x1 at N4 → x1 + 3; x2 at N0 → ? (Δ ~1e16..~1e19); z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → ? (~1e17..~1e20); z5 → 1; z6 → 4; z7 → 1; z8 → 1; … | ~1e35, ~1e41 |
| 5 | 2 | R C→C | N5 b, N4 d, N2 f, N0 b | at N2: `∅` → `b^* f^* h^* b^* d^* i^*` | x0 at N5 → x0 − 1; x1 at N4 → x1 + 1; x2 at N2 → x2 − 1; x3 at N0 → ? (Δ −~1e27..−~1e17); z0 → 1; z1 → 2; z2 → 1; z3 → ? (~1e17..~1e28); z4 → 4; z5 → 1 | ~1e36, ~1e57 |
| 6 | 2 | R C→C | N5 b, N4 d, N0 b | at N3: `∅` → `a^* j^* f^* g^* b^* c^* d^* e^* j^* f^* h^* b^* d^*` | x0 at N5 → x0 − 3; x1 at N4 → x1 + 3; x2 at N0 → ? (Δ −~1e23..−~1e19); z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → ? (~1e20..~1e24); z5 → 1; z6 → 4; z7 → 1; z8 → 1; … | ~1e41, ~1e50 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB` and `python3 tools/ruledraft/deepview.py 1RB0LD_1RC---_0RD0RE_1LE0RF_0LA0LD_1RD0RB`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 45 of the 19999 observed consecutive visits.

- `visit_R_1` (15 visits): `L 0 (11)^v0 1 1 1 C> 1 0^inf` → `L 0 (11)^v0 1 0 1 0 1 0 F> 1 0^inf`
- `visit_R_2` (15 visits): `L 0 (1)^2*v3+5 0 (10)^2*v1+2 F> 1 0^inf` → `L 0 (1)^2*v3+1 0 (10)^2*v1+4 0 1 0 D> 1 0^inf`
- `visit_R_3` (15 visits): `L 0 (1)^2*v3+5 0 (10)^2*v1+4 0 1 0 D> 1 0^inf` → `L 0 (1)^2*v3+1 0 (10)^2*v1+6 0 1 0 0 1 D> 1 0^inf`
