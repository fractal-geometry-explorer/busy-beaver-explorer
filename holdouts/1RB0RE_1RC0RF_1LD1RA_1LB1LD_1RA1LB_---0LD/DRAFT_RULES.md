# Draft rule table: `1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A gap of X zeros is eaten in X/4 rounds; then the tail is edited and the next gap is (3X+d)/2. The map depends only on (X mod 4, tail); 2,009 phases without a halt, and no halting entry seen even for the other residues. Deepest run so far: no halt in 7.40·10^110,012 steps (region-memo accelerator). With free residues a halting tail is reachable (a word of 170 residues), so a proof must use the digits of the 3/2 orbit.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 10 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^939 steps; between its phase starts there are 122 kinds of change in 161 phases, and 12 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 23784 visits (from step 20972504). **Verdict: drafted** (a short table covers the run). Kinds: 10 in 19999 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 0`

Last tape (from the left): `a^46529 b^3 a^4 b^849 a^11 b^8 a^4 b^16 a^4 b^18 a^4 b^20 a^4 b^12 a^4 b^18 a^8 b^10 a^8`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19980 | L D→D | N0 a, N3 b |  | x0 at N0 → x0 + 6; x1 at N3 → x1 − 4 | 62, 80, 98, … |
| 2 | 8 | L B→D | N0 a, N1 b |  | x0 at N0 → x0 + 3; x1 at N1 → x1 − 2 | 11 |
| 3 | 2 | L D→B | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N0 → x0 − 3; x1 at N1 → 5; x2 at N2 → 4; x3 at N3 → ? (Δ 9415..14143); x4 at N4 → ? (Δ 7..19); x5 at N5 → ? (Δ 2..8); x6 at N7 → x6 + 8; x7 at F3 → x7 − 6; x8 at F2 → x8 − 4; x9 at F1 → x9 + 8; z0 → 10; z1 → 8 | 36 |
| 4 | 2 | L D→D | N0 a | at N3: `b^*` → `0` | x0 at N0 → x0 + 6 | 63782, 95642 |
| 5 | 2 | L D→B | N0 a, N1 b, N2 a, N4 a, N5 b | at N3: `0` → `b^*` | x0 at N0 → 2; x1 at N1 → ? (Δ 21248..31868); x2 at N2 → x2 + 7; x3 at N4 → 4; x4 at N5 → x4 − 4; z0 → ? (8..20) | 106406, 159446 |
| 6 | 1 | L D→B | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F5 b, F4 a, F3 b | at F1: `b^* a^*` → `∅` | x0 at N0 → x0 − 9447; x1 at N1 → x1 + 9446; x2 at N2 → x2 + 7; x3 at N3 → x3 + 25; x4 at N4 → x4 − 19; x5 at N5 → x5 + 18; x6 at N7 → x6 − 12; x7 at F5 → x7 + 6; x8 at F4 → x8 + 4; x9 at F3 → x9 − 8 | 47430 |
| 7 | 1 | L D→D | N0 a, N2 a, N3 b, N4 a, N5 b, N7 b, F5 b, F4 a, F3 b | at F1: `b^* a^*` → `∅` | x0 at N0 → x0 + 6; x1 at N2 → x1 + 13; x2 at N3 → x2 + 22; x3 at N4 → x3 − 7; x4 at N5 → x4 − 8; x5 at N7 → x5 − 8; x6 at F5 → x6 + 6; x7 at F4 → x7 + 4; x8 at F3 → x8 − 8 | 42578 |
| 8 | 1 | L D→B | N0 a, N1 b, N2 a, N3 b |  | x0 at N0 → x0 − 14169; x1 at N1 → x1 + 14168; x2 at N2 → x2 + 6; x3 at N3 → x3 − 3 | 70920 |
| 9 | 1 | L D→B | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F5 b, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N0 → x0 − 3; x1 at N1 → x1 − 21244; x2 at N2 → x2 − 7; x3 at N3 → x3 + 21225; x4 at N4 → x4 + 7; x5 at N5 → x5 + 2; x6 at N7 → x6 − 2; x7 at F5 → x7 + 8; x8 at F3 → x8 − 6; x9 at F2 → x9 − 4; x10 at F1 → x10 + 8; z0 → 10; … | 36 |
| 10 | 1 | L D→B | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F7 b, F5 b, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N0 → x0 − 3; x1 at N1 → x1 − 31864; x2 at N2 → x2 − 7; x3 at N3 → x3 + 31857; x4 at N4 → x4 + 7; x5 at N5 → x5 − 8; x6 at N7 → x6 − 2; x7 at F7 → x7 − 2; x8 at F5 → x8 + 8; x9 at F3 → x9 − 6; x10 at F2 → x10 − 4; x11 at F1 → x11 + 8; … | 36 |

**Phase level, side L.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L D→D | N3 b, N4 a, N5 b |  | x0 at N3 → x0 + 4722; x1 at N4 → x1 + 12; x2 at N5 → x2 − 6 | 50365036 |
| 2 | 1 | L D→D | N3 b, N4 a, N5 b, N7 b, F5 b, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N3 → x0 + 7080; x1 at N4 → x1 − 12; x2 at N5 → x2 − 2; x3 at N7 → x3 − 2; x4 at F5 → x4 + 8; x5 at F3 → x5 − 6; x6 at F2 → x6 − 4; x7 at F1 → x7 + 8; z0 → 10; z1 → 8 | 113142266 |
| 3 | 1 | L D→D | N3 b, N5 b, N7 b, F7 b, F5 b, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N3 → x0 + 10620; x1 at N5 → x1 − 12; x2 at N7 → x2 − 2; x3 at F7 → x3 − 2; x4 at F5 → x4 + 8; x5 at F3 → x5 − 6; x6 at F2 → x6 − 4; x7 at F1 → x7 + 8; z0 → 10; z1 → 8 | 254301476 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 110621 macro steps, about 10^939 machine steps, ended by budget. Each token is a run of one 4-cell block. 4000 end visits (10^439 to 10^939 steps); 165 kinds of change, top 10 cover 63%.

Blocks: `a = 1111`, `b = 1000`, `c = 0000`, `d = 0111`, `e = 0011`, `f = 1100`, `g = 1110`, `h = 0001`, `i = 1101`, `j = 1011`

Last tape: `a^13628250659217811277985090699189777035690664669901815325986796861538570773321530058702037595411784466363642960248252240681037393917709633141331393108172949729109326587789510135044740991205643105187560708951881977087560527644193574241006537792408269679870273606688041157231945726735691841187645400707719741127114277405843160752980464622095525995841117906873330099913384000479687013864930827260527502087850717579782724535057909567900985662601371432846638256705758134559467 g^1 e^1 f^1 h^1 a^5 f^1 a^1 c^7 a^1 c^9 e^1 f^1 c^11 e^1 f^1 c^8 e^1 f^1 c^5 e^1 f^1 c^9 a^1 c^13 a^1 c^4 e^1 f^1 c^1 a^1 c^15 `

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 709 | L B→D | N1 c | at N0: `b^*` → `a^* b^* a^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 56 |
| 2 | 367 | L B→D | N0 a, N2 c | at N1: `∅` → `g^* e^*` | x0 at N0 → ? (Δ 1..~1e468); x1 at N2 → ? (Δ −~1e468..-2); z0 → 1; z1 → 1 | 108, ~1e440, ~1e440, … |
| 3 | 355 | L D→D | N0 a | at N3: `c^*` → `∅` | x0 at N0 → ? (Δ ~1e219..~1e468) | ~1e439, ~1e441, ~1e442, … |
| 4 | 339 | L B→D | N0 a | at N1: `f^* c^*` → `g^* e^* f^*` | x0 at N0 → 3/2·y1 − 1; z0 → 1; z1 → 1; z2 → 1 | ~1e441, ~1e442, ~1e446, … |
| 5 | 175 | L D→D | N0 a | at N3: `f^* c^* h^*` → `i^*` | x0 at N0 → x0 + 3; z0 → 1 | ~1e221, ~1e221, ~1e224, … |
| 6 | 118 | L D→B | N0 a, N4 a, N5 c | at N1: `b^* a^* d^*` → `f^* c^* d^* a^* c^*` | x0 at N0 → 1; x1 at N4 → 1; x2 at N5 → x2 − 1; z0 → 1; z1 → x0 − 1; z2 → 1; z3 → 2; z4 → x1 | ~1e220, ~1e225, ~1e227, … |
| 7 | 116 | L D→B | N5 a, N6 c | at N0: `a^* b^* a^* c^* d^*` → `b^* c^* d^* a^* c^*` | x0 at N5 → 1; x1 at N6 → x1 − 1; z0 → 1; z1 → y0 + 3/2·y3 − 1/2; z2 → 1; z3 → 2; z4 → x0 | ~1e229, ~1e260, ~1e261, … |
| 8 | 112 | L D→B | N0 a | at N1: `b^* a^* b^*` → `f^* c^* d^* a^*` | x0 at N0 → 1; z0 → 1; z1 → x0 − 1; z2 → 1; z3 → y1 + 1 | ~1e226, ~1e226, ~1e227, … |

**Phase level, side L.** 162 phase starts, 122 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 7 | L B→B | N3 a, N4 c | at N0: `b^* c^* d^*` → `a^* f^* c^* h^* a^* f^* c^* e^* f^* c^*` | x0 at N3 → 1; x1 at N4 → x1 − 1; z0 → 1; z1 → 1; z2 → ? (~1e238..~1e456); z3 → 1; z4 → 2; z5 → 1; z6 → by x0 mod 2: x0≡0: 4, x0≡1: 3/2·x0 − 7/2; z7 → 1; z8 → 1; z9 → by x0 mod 2: x0≡0: x0 − 3, x0≡1: 1/4·x0 + 3/4 | ~1e477, ~1e729, ~1e787, … |
| 2 | 7 | L B→B | N2 c, N6 c | at M: `∅` → `e^* f^* c^* e^* f^*` | x0 at N2 → 9/4·x0 − 5/4; x1 at N6 → 1; z0 → 1; z1 → 1; z2 → x1 − 1; z3 → 1; z4 → 1 | ~1e616, ~1e682, ~1e730, … |
| 3 | 4 | L B→B | N2 c | at M: `∅` → `e^* f^*` | x0 at N2 → 3/2·x0 − 1/2; z0 → 1; z1 → 1 | ~1e470, ~1e607, ~1e659, … |
| 4 | 3 | L B→B | N1 c, N3 a | at N4: `e^* f^* e^*` → `c^* e^* a^*` | x0 at N1 → ? (Δ ~1e241..~1e387); x1 at N3 → ? (Δ 1..12); z0 → 4; z1 → 1; z2 → ? (1..2) | ~1e484, ~1e665, ~1e775 |
| 5 | 3 | L B→B | N3 a, N4 c | at N0: `b^* c^* d^*` → `a^* f^* c^* h^* g^* c^* a^* c^*` | x0 at N3 → 1; x1 at N4 → ? (Δ -2..-1); z0 → 1; z1 → 1; z2 → ? (~1e263..~1e419); z3 → 1; z4 → 1; z5 → 6; z6 → ? (1..2); z7 → ? (1..11) | ~1e527, ~1e651, ~1e839 |
| 6 | 3 | L B→B | N2 c, N5 c | at N5: `∅` → `e^* f^*` | x0 at N2 → 3/2·x0 + 5/2; x1 at N5 → x1 − 2; z0 → 1; z1 → 1 | ~1e557, ~1e825, ~1e839 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD` and `python3 tools/ruledraft/deepview.py 1RB0RE_1RC0RF_1LD1RA_1LB1LD_1RA1LB_---0LD`.
