# Draft rule table: `1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F07. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A stack of counters at the right end: the top block is converted two or four cells per visit, and each pop starts a top about 2.5 times larger while the deeper blocks tick slowly (open). Accelerated run: no halt in 2.09e11595 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 10 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 6) reached about 10^69 steps; between its phase starts there are 10 kinds of change in 10 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 38085 visits (from step 225715220). **Verdict: drafted** (a short table covers the run). Kinds: 10 in 19999 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 1`, `b = 10`

Last tape (from the left): `a^8 0 b^5 0 a^3 0 b^6 0 a^7 0 b^4 0 a^3 0 b^2 0 a^3 0 b^3 0 b^4 0 a^5 0 b^4 0 a^3 0 b^5 0 a^5 0 b^6 0 a^865 0 b^14 0 a^5 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 13273 | R C→C | N3 a, N1 b |  | x0 at N3 → x0 − 2; x1 at N1 → x1 + 2 | 3334, 3342, 3350, … |
| 2 | 6710 | R C→C | N5 a, N3 b, N1 b |  | x0 at N5 → x0 − 4; x1 at N3 → x1 + 2; x2 at N1 → x2 + 1 | 118, 138, 158, … |
| 3 | 2 | R C→C | N1 b | at N3: `a^* 0` → `∅` | x0 at N1 → x0 + 3 | 15358, 38398 |
| 4 | 2 | R C→B | N5 a, N3 b, N0 a | at N1: `b^*` → `∅` | x0 at N5 → x0 − 4; x1 at N3 → x1 + 2; x2 at N0 → ? (Δ 7680..19200) | 23076, 57644 |
| 5 | 2 | R B→F | N0 a | at N0: `∅` → `0 b^* 1` | x0 at N0 → x0 − 3; z0 → 2 | 19 |
| 6 | 2 | R F→C | N3 a, N1 b | at N0: `1` → `0101` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2 | 39 |
| 7 | 2 | R C→C | N3 a, N1 b | at N0: `0101` → `0100 a^*` | x0 at N3 → x0 − 4; x1 at N1 → x1 + 2; z0 → 2 | 58 |
| 8 | 2 | R C→C | N4 a, N2 b | at N1: `0100` → `010010` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2 | 78 |
| 9 | 2 | R C→C | N4 a, N2 b | at N1: `010010` → `0100 b^*` | x0 at N4 → x0 − 4; x1 at N2 → x1 + 2; z0 → 2 | 98 |
| 10 | 2 | R C→C | M a, M b, M a, N7 b, N5 a, N3 b | at N2: `0100 b^*` → `∅` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at M → ? (Δ 4..6); x3 at N7 → 3; x4 at N5 → ? (Δ 7674..19194); x5 at N3 → ? (Δ -4798..-1918) | 46332, 115478 |

**Phase level, side R.** 4 phase starts (a change of a kind not seen in the last four), 2 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R C→C | M a, M b, M a, N7 b, N5 a, N3 b | at N2: `0100 b^*` → `∅` | x0 at M → x0 − 4; x1 at M → x1 + 2; x2 at M → ? (Δ 4..6); x3 at N7 → 3; x4 at N5 → x4 + 16; x5 at N3 → ? (Δ 1912..4792) | 36932986, 230572692 |
| 2 | 1 | R C→C | N7 a, N5 b, N3 a, N1 b | at N0: `∅` → `0100 b^*` | x0 at N7 → x0 − 4; x1 at N5 → x1 + 2; x2 at N3 → x2 + 11504; x3 at N1 → x3 − 1912; z0 → 3 | 88516252 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6` (block size and back symbol chosen by its probe), 125311 macro steps, about 10^69 machine steps, ended by budget. Each token is a run of one 6-cell block. 1197 end visits (10^47 to 10^69 steps); 149 kinds of change, top 10 cover 45%.

Blocks: `a = 000001`, `b = 111111`, `c = 101010`, `d = 011101`, `e = 010101`, `f = 010100`, `g = 101001`, `h = 110101`, `i = 001110`, `j = 010011`, `k = 111010`, `l = 111110`, `m = 011111`, `n = 111101`, `o = 100111`, `p = 001111`, `q = 010010`, `r = 001010`, `s = 111001`, `t = 100101`, `u = 001001`

Last tape: `a^1 b^1 c^2 d^1 e^1 f^1 b^1 c^1 g^1 h^1 i^1 c^1 e^1 j^1 k^1 c^1 d^1 e^1 j^1 k^1 c^1 g^1 b^144 e^4 f^1 l^1 c^1 m^1 b^177 n^1 e^4 j^1 k^1 g^1 b^223 e^3 j^1 c^1 m^1 b^105 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 98 | R A→C | N1 b | at N0: `f^*` → `n^* e^* f^* t^*` | x0 at N1 → x0 − 2; z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 98 |
| 2 | 89 | R B→C | N0 b | at N0: `∅` → `n^* e^* u^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 1 | 56 |
| 3 | 52 | R C→C | none | at N4: `b^* n^* e^* f^* t^*` → `n^* e^* f^* t^* e^*` | z0 → 1; z1 → y0 + 1; z2 → 1; z3 → 1; z4 → 1/2·y0 | ~1e41, ~1e44, ~1e45, … |
| 4 | 49 | R C→C | N2 b | at N0: `q^*` → `e^* q^* e^*` | x0 at N2 → ? (Δ −~1e33..-2); z0 → ? (2..~1e33); z1 → 1; z2 → ? (1..~1e33) | 174, ~1e41, ~1e44, … |
| 5 | 49 | R C→C | N3 b, N1 e | at N0: `∅` → `e^*` | x0 at N3 → ? (Δ −~1e33..-2); x1 at N1 → ? (Δ 2..~1e33); z0 → ? (1..~1e33) | 234, ~1e44, ~1e46, … |
| 6 | 45 | R C→C | N4 b, N2 e | at N0: `∅` → `e^*` | x0 at N4 → ? (Δ −~1e33..-2); x1 at N2 → ? (Δ 2..~1e33); z0 → ? (1..~1e33) | 294, ~1e43, ~1e45, … |
| 7 | 44 | R C→C | none | at N2: `b^* n^* q^*` → `n^* e^* q^* e^*` | z0 → 1; z1 → y0; z2 → 1; z3 → 1/2·y0 | ~1e42, ~1e45, ~1e50, … |
| 8 | 40 | R C→C | none | at N3: `b^* n^* e^* u^*` → `n^* e^* u^* e^*` | z0 → 1; z1 → y0 + 1; z2 → 1; z3 → 1/2·y0 | ~1e41, ~1e45, ~1e51, … |

**Phase level, side R.** 11 phase starts, 10 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→A | N5 b | at N4: `h^* e^* r^* g^* b^*` → `n^* e^* i^* g^* b^* h^* e^* p^* l^* c^* m^* b^* n^* e^* i^* g^* b^* n^* e^* i^* g^* b^* e^* f^* c^* o^* b^* f^*` | x0 at N5 → x0 − 1; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → ~1e25; z5 → 1; z6 → 6; z7 → 1; z8 → 1; z9 → 1; z10 → 1; … | ~1e55 |
| 2 | 1 | R A→A | N6 b, N1 b | at N5: `∅` → `h^* e^* f^* b^* c^* m^* b^* e^* j^* c^* m^* b^* h^* e^* p^* c^* o^* b^* e^* j^* c^* m^* b^* n^* e^* j^* k^* g^* b^* n^* e^* j^* k^* g^* b^* e^* p^* k^* g^* b^* h^* e^* f^* k^* o^* b^* h^* e^* f^* b^* c^* m^* b^* h^* e^* p^* c^* o^* b^* n^* e^* j^* k^* g^* b^*` | x0 at N6 → x0 − 3; x1 at N1 → x1 + ~1e27; z0 → 1; z1 → 4; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → ~1e26; z7 → 3; z8 → 1; z9 → 1; … | ~1e57 |
| 3 | 1 | R A→B | N6 b | at N5: `e^* f^* c^* o^* b^* f^*` → `h^* e^* f^* b^* c^* m^* b^* e^* j^* c^* m^* b^* h^* e^* r^* g^* b^*` | x0 at N6 → x0 − 3; z0 → 1; z1 → 4; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → ~1e28; z7 → 3; z8 → 1; z9 → 1; z10 → 1; … | ~1e58 |
| 4 | 1 | R B→B | N5 b, N0 b | at N4: `∅` → `n^* e^* i^* g^* b^* h^* e^* p^* c^* o^* b^* h^* e^* p^* c^* o^* b^* h^* e^* f^* k^* o^* b^* e^* j^* c^* m^* b^* e^* j^* c^* m^* b^*` | x0 at N5 → x0 − 1; x1 at N0 → x1 − ~1e27; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → ~1e27; z5 → 1; z6 → 4; z7 → 1; z8 → 1; z9 → 1; … | ~1e57 |
| 5 | 1 | R B→B | N5 b, N0 b | at N4: `∅` → `n^* e^* i^* g^* b^* n^* e^* i^* g^* b^* h^* e^* f^* k^* o^* b^* h^* e^* f^* k^* o^* b^* n^* e^* j^* k^* g^* b^* h^* e^* f^* k^* o^* b^* h^* e^* f^* k^* o^* b^* n^* e^* j^* k^* g^* b^* h^* e^* f^* k^* o^* b^* h^* e^* f^* b^* c^* m^* b^* h^* e^* p^* l^* c^* m^* b^* e^* j^* c^* m^* b^*` | x0 at N5 → x0 − 1; x1 at N0 → x1 − ~1e26; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → ~1e26; z5 → 1; z6 → 3; z7 → 1; z8 → 1; z9 → ~1e26; … | ~1e55 |
| 6 | 1 | R B→B | N5 b, N0 b | at N4: `∅` → `n^* e^* i^* g^* b^* e^* p^* k^* g^* b^* h^* e^* f^* k^* o^* b^* e^* f^* l^* c^* m^* b^* e^* f^* l^* c^* m^* b^* e^* j^* c^* m^* b^*` | x0 at N5 → x0 − 1; x1 at N0 → x1 + ~1e25; z0 → 1; z1 → 3; z2 → 1; z3 → 1; z4 → ~1e26; z5 → 6; z6 → 1; z7 → 1; z8 → 1; z9 → ~1e27; … | ~1e56 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA` and `python3 tools/ruledraft/deepview.py 1RB---_0RC0RD_1LD0RF_0LE0LC_1RA0LC_1RC0RA`.
