# Draft rule table: `1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A Collatz-like 3/2 map g -> 3g/2 + c on a gap of zeros at the left end, whose residues mod 4 are written into a slowly growing stack on the right; the sweep rule is proved in Lean, the epoch map is checked; open. Deepest run so far: no halt in 8.72·10^110,443 steps (region-memo accelerator). With free residues a halting tail is reachable (a word of 171 residues).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 10 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^922 steps; between its phase starts there are 155 kinds of change in 182 phases, and 1 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 23794 visits (from step 20973586). **Verdict: drafted** (a short table covers the run). Kinds: 10 in 19999 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 0`

Last tape (from the left): `a^46529 b^3 a^4 b^849 a^11 b^8 a^4 b^16 a^4 b^18 a^4 b^20 a^4 b^12 a^4 b^18 a^8 b^28 a^4 b^2 a^4`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19980 | L C→C | N0 a, N3 b |  | x0 at N0 → x0 + 6; x1 at N3 → x1 − 4 | 62, 80, 98, … |
| 2 | 8 | L A→C | N0 a, N1 b |  | x0 at N0 → x0 + 3; x1 at N1 → x1 − 2 | 11 |
| 3 | 2 | L C→A | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F5 b, F4 a, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N0 → x0 − 3; x1 at N1 → 5; x2 at N2 → 4; x3 at N3 → ? (Δ 9415..14143); x4 at N4 → ? (Δ 7..19); x5 at N5 → ? (Δ 2..8); x6 at N7 → x6 + 8; x7 at F5 → x7 − 6; x8 at F4 → x8 − 4; x9 at F3 → x9 − 10; x10 at F2 → x10 + 4; x11 at F1 → x11 + 26; … | 36 |
| 4 | 2 | L C→C | N0 a | at N3: `b^*` → `0` | x0 at N0 → x0 + 6 | 63782, 95642 |
| 5 | 2 | L C→A | N0 a, N1 b, N2 a, N4 a, N5 b | at N3: `0` → `b^*` | x0 at N0 → 2; x1 at N1 → ? (Δ 21248..31868); x2 at N2 → x2 + 7; x3 at N4 → 4; x4 at N5 → x4 − 4; z0 → ? (8..20) | 106406, 159446 |
| 6 | 1 | L C→A | N0 a, N1 b, N2 a, N3 b, N4 a, N5 b, N7 b, F7 b, F6 a, F5 b, F4 a, F3 b | at F1: `b^* a^*` → `∅` | x0 at N0 → x0 − 9447; x1 at N1 → x1 + 9446; x2 at N2 → x2 + 7; x3 at N3 → x3 + 25; x4 at N4 → x4 − 19; x5 at N5 → x5 + 18; x6 at N7 → x6 − 12; x7 at F7 → x7 + 6; x8 at F6 → x8 + 4; x9 at F5 → x9 + 10; x10 at F4 → x10 − 4; x11 at F3 → x11 − 26 | 47430 |
| 7 | 1 | L C→C | N0 a, N2 a, N3 b, N4 a, N5 b, N7 b, F7 b, F6 a, F5 b, F4 a, F3 b | at F1: `b^* a^*` → `∅` | x0 at N0 → x0 + 6; x1 at N2 → x1 + 13; x2 at N3 → x2 + 22; x3 at N4 → x3 − 7; x4 at N5 → x4 − 8; x5 at N7 → x5 − 8; x6 at F7 → x6 + 6; x7 at F6 → x7 + 4; x8 at F5 → x8 + 10; x9 at F4 → x9 − 4; x10 at F3 → x10 − 26 | 42578 |
| 8 | 1 | L C→A | N0 a, N1 b, N2 a, N3 b |  | x0 at N0 → x0 − 14169; x1 at N1 → x1 + 14168; x2 at N2 → x2 + 6; x3 at N3 → x3 − 3 | 70920 |
| 9 | 1 | L C→A | many F a, many F b, many N a, many N b | at F0: `∅` → `b^* a^*` | z0 → 2; z1 → 4 | 36 |
| 10 | 1 | L C→A | many F a, many F b, many M b, many N a, many N b | at F0: `∅` → `b^* a^*` | z0 → 2; z1 → 4 | 36 |

**Phase level, side L.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | L C→C | N3 b, N4 a, N5 b |  | x0 at N3 → x0 + 4722; x1 at N4 → x1 + 12; x2 at N5 → x2 − 6 | 50365036 |
| 2 | 1 | L C→C | N3 b, N4 a, N5 b, N7 b, F7 b, F5 b, F4 a, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N3 → x0 + 7080; x1 at N4 → x1 − 12; x2 at N5 → x2 − 2; x3 at N7 → x3 − 2; x4 at F7 → x4 + 8; x5 at F5 → x5 − 6; x6 at F4 → x6 − 4; x7 at F3 → x7 − 10; x8 at F2 → x8 + 4; x9 at F1 → x9 + 26; z0 → 2; z1 → 4 | 113142266 |
| 3 | 1 | L C→C | N3 b, N5 b, N7 b, M b, F7 b, F5 b, F4 a, F3 b, F2 a, F1 b | at F0: `∅` → `b^* a^*` | x0 at N3 → x0 + 10620; x1 at N5 → x1 − 12; x2 at N7 → x2 − 2; x3 at M → x3 − 2; x4 at F7 → x4 + 8; x5 at F5 → x5 − 6; x6 at F4 → x6 − 4; x7 at F3 → x7 − 10; x8 at F2 → x8 + 4; x9 at F1 → x9 + 26; z0 → 2; z1 → 4 | 254301476 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 134045 macro steps, about 10^922 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^406 to 10^922 steps); 157 kinds of change, top 10 cover 66%.

Blocks: `a = 111111`, `b = 111110`, `c = 001111`, `d = 000000`, `e = 000111`, `f = 110000`, `g = 111100`, `h = 000011`, `i = 110001`, `j = 111000`, `k = 110011`, `l = 100011`, `m = 100000`, `n = 001100`, `o = 011111`, `p = 000001`, `q = 011110`, `r = 101111`, `s = 111011`, `t = 101100`

Last tape: `m^1 d^48090542701189207980465230049902529990827684312109505845077398559372612861334528241243842374996887991317121504745563836244207733960520851168250505502010523969361799957826164790364952054896213790611405009735682036703802150589497856088577302538470103207062271690389013152072058053037799446617085504523858911482019342063961420090181800269371362748916497569381763685038539674946299505574172221892296421543915475648555532662887238790139703564319085233247491862076901 o^1 a^1 e^1 m^1 d^6 h^1 f^1 c^1 d^10 c^1 d^2 h^1 f^1 e^1 m^1 h^1 f^1 d^7 g^1 d^3 h^1 f^1 d^1 h^1 f^1 d^2 g^1 d^2 a^1 f^1 g^1 d^3 h^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 486 | L A→C | N1 d | at N0: `m^*` → `a^* b^* c^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 118 |
| 2 | 465 | L C→C | N0 a | at N3: `d^*` → `∅` | x0 at N0 → x0 + 3/2·y0 | ~1e207, ~1e208, ~1e209, … |
| 3 | 446 | L A→C | N0 a, N1 d | at N1: `∅` → `b^* c^*` | x0 at N0 → ? (Δ 1..~1e459); x1 at N1 → ? (Δ −~1e459..-2); z0 → 1; z1 → 1 | 188, ~1e409, ~1e413, … |
| 4 | 363 | L C→C | N0 a, N3 d |  | x0 at N0 → ? (Δ 3..~1e460); x1 at N3 → ? (Δ −~1e460..-2) | 294, 348, 402, … |
| 5 | 264 | L C→C | N2 d | at N0: `∅` → `a^*` | x0 at N2 → ? (Δ −~1e460..-2); z0 → ? (3..~1e460) | 240, ~1e407, ~1e409, … |
| 6 | 211 | L C→C | none | at N0: `b^* c^* d^*` → `a^* b^* c^*` | z0 → 3/2·y2; z1 → 1; z2 → 1 | ~1e408, ~1e413, ~1e414, … |
| 7 | 133 | L C→A | none | at N0: `a^* b^* c^* d^* e^* a^* f^*` → `m^* d^* o^* a^* d^* c^*` | z0 → 1; z1 → y0 + 3/2·y3 + 1/2; z2 → 1; z3 → 1; z4 → y5; z5 → 1 | ~1e204, ~1e205, ~1e213, … |
| 8 | 96 | L C→C | N5 d | at N0: `a^* b^* c^* o^* a^*` → `b^* c^* d^* p^* a^* g^* d^* g^*` | x0 at N5 → x0 − 1; z0 → 1; z1 → 1; z2 → y0 − 1; z3 → 1; z4 → 1; z5 → 1; z6 → y4; z7 → 1 | ~1e204, ~1e205, ~1e206, … |

**Phase level, side L.** 183 phase starts, 155 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 6 | L C→C | N3 d, N5 d | at N5: `∅` → `c^*` | x0 at N3 → 3/2·x0 + 2; x1 at N5 → x1 − 1; z0 → 1 | ~1e489, ~1e538, ~1e560, … |
| 2 | 5 | L A→C | none | at N0: `a^* d^* e^* a^* k^* f^*` → `b^* c^* d^* p^* a^* g^* d^* c^*` | z0 → 1; z1 → 1; z2 → 9/4·y1 − 5/2; z3 → 1; z4 → 3; z5 → 1; z6 → ? (3..7); z7 → 1 | ~1e565, ~1e592, ~1e716, … |
| 3 | 4 | L C→A | N3 d, N5 a, N6 d | at N0: `a^* b^* c^*` → `m^*` | x0 at N3 → 3/2·x0 + 3/2; x1 at N5 → x1 + 2; x2 at N6 → x2 − 1; z0 → 1 | ~1e407, ~1e434, ~1e483, … |
| 4 | 4 | L A→A | N1 d, N3 d | at N3: `∅` → `c^*` | x0 at N1 → 3/2·x0 + 3/2; x1 at N3 → x1 − 1; z0 → 1 | ~1e464, ~1e507, ~1e764, … |
| 5 | 4 | L C→C | N3 d | at N5: `d^*` → `c^*` | x0 at N3 → 3/2·x0 + 2; z0 → 1 | ~1e514, ~1e826, ~1e826, … |
| 6 | 3 | L C→C | N3 d, N6 d | at N5: `c^*` → `d^* g^*` | x0 at N3 → 3/2·x0 + 2; x1 at N6 → x1 − 1; z0 → 1; z1 → 1 | ~1e489, ~1e514, ~1e825 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE` and `python3 tools/ruledraft/deepview.py 1RB1RF_1LC1RD_1LA1LC_1RA0RE_1RD1LA_---0LE`.
