# Draft rule table: `1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F10. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer whose right part is long runs of the pairs 10 separated by the defect 111 0101, and whose left part is a period-20 structure followed by a period-10 comb; the runs on the right grow and split unevenly, with no known rule.

**Why a rule table is or is not there yet.** At 10^9 steps the 19315 visits to the tape ends show 980 different kinds of change (391 of them first seen in the second half); the 10 most common cover only 89%. Changes stay near the ends (only 11% of visits reach the far half; median 3 words changed). The number of words on the tape keeps growing (1 → 126 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 5b) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 19317 of 19317 visits (from step 1). **Verdict: open-ended** (new kinds of change keep appearing). Kinds: 980 in 19315 consecutive same-side pairs; top 5 cover 88%, top 10 89%, kinds seen 3 or more times 96%. Cells not in repeated words: 0.2%.

Words: `a = 1010101110`, `b = 10`, `c = 1011`, `d = 0101110110`, `e = 1`

Last tape (from the left): `c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 c^2 0 c^3 00 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9753 | R E→E | M a, N5 b, N0 b |  | x0 at M → x0 + 1; x1 at N5 → x1 − 2; x2 at N0 → x2 − 2 | 176, 204, 218, … |
| 2 | 3640 | R E→E | N2 e, N0 b | at N1: `∅` → `010 e^*` | x0 at N2 → x0 − 1; x1 at N0 → x1 − 1; z0 → 2 | 38, 52, 66, … |
| 3 | 3529 | R E→E | M b, N5 b, N4 e, N0 b | at N3: `010 e^*` → `∅` | x0 at M → x0 + 2; x1 at N5 → x1 − 2; x2 at N4 → x2 + 1; x3 at N0 → x3 + 3 | 432, 726, 1216, … |
| 4 | 64 | L C→B | M c, M c, M d | at N0: `∅` → `e^* 0 e^* 0 e^* 00` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 4; z1 → 3; z2 → 2 | 373, 387, 461, … |
| 5 | 57 | L B→C | M c, M c, M d | at N0: `e^* 0 e^* 0 e^*` → `c^* 0 c^*` | x0 at M → x0 − 1; x1 at M → x1 + 1; x2 at M → x2 − 1; z0 → 2; z1 → 3 | 346, 434, 508, … |
| 6 | 24 | R E→E | M a, N5 b | at N4: `e^* 010 e^* 0 b^*` → `∅` | x0 at M → x0 + 1; x1 at N5 → y2 + 3 | 126, 154, 210, … |
| 7 | 23 | R E→E | M a, N7 e, N5 b | at N4: `e^* 010 e^* 0 b^*` → `∅` | x0 at M → x0 + 1; x1 at N7 → x1 + 1; x2 at N5 → y2 + 3 | 144, 172, 228, … |
| 8 | 19 | R E→E | N7 b, N6 e, N0 b | at N5: `0 e^*` → `∅` | x0 at N7 → x0 + 4; x1 at N6 → x1 + 1; x2 at N0 → x2 − 2 | 96, 236, 432, … |
| 9 | 16 | R E→E | M b, N2 e, N0 b | at N5: `b^* e^* 010` → `∅` | x0 at M → x0 + 2; x1 at N2 → x1 + 1; x2 at N0 → x2 + 3 | 432, 726, 1216, … |
| 10 | 15 | R E→E | N3 b, N0 b |  | x0 at N3 → x0 + 2; x1 at N0 → x1 − 1 | 38, 52, 66, … |

**Phase level, side R.** 47 phase starts (a change of a kind not seen in the last four), 24 kinds of change between consecutive starts, top 10 cover 70%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 12 | R E→E | M a, M b, M b, M b | at N7: `e^* 0 b^* e^* 010 e^* 0 b^*` → `∅` | x0 at M → x0 + 1/2·y1 + 3/2; x1 at M → x1 + 2; x2 at M → x2 − 7; x3 at M → -1·y1 + y4 + 14 | 142146, 535488, 625712, … |
| 2 | 7 | R E→E | M a, N0 b | at M: `0 b^* e^* 0 b^* e^*` → `∅` | x0 at M → x0 + 1/2·x1 + 7/2; x1 at N0 → -1·x1 + y2 − 7 | 4753, 71735, 427553, … |
| 3 | 4 | R E→E | N2 e, N0 b | at M: `010 e^* 0 b^* e^* 0 a^* 10 e^* 0 e^* 0 b^* e^* 0 b^*` → `0 b^* e^* 0 a^* 10 e^* 0 e^* 0 b^* e^* 0 b^* e^* 010` | x0 at N2 → x0 − 1; x1 at N0 → ? (Δ 33..35); z0 → 5; z1 → 3; z2 → y3 + 2; z3 → 2; z4 → 3; z5 → 3; z6 → 2; z7 → ? (45..47); z8 → 3 | 38750, 389798, 628396, … |
| 4 | 3 | R E→E | M a, M b, M b, N2 e, N0 b | at N7: `0 b^* e^* 0 b^*` → `010` | x0 at M → x0 + 4; x1 at M → x1 − 2; x2 at M → 1163; x3 at N2 → x3 − 1; x4 at N0 → ? (Δ 719..1045) | 5161910, 14477008, 18718372 |
| 5 | 1 | R E→E | M a, N5 b, N0 b | at M: `010 e^* 0 b^* e^*` → `∅` | x0 at M → x0 + 2; x1 at N5 → x1 − 10; x2 at N0 → x2 + 36 | 12858 |
| 6 | 1 | R E→E | M a, N5 b, N0 b | at N3: `∅` → `0 b^* e^* 0 b^* e^*` | x0 at M → x0 − 2; x1 at N5 → x1 + 4; x2 at N0 → x2 − 16; z0 → 3; z1 → 2; z2 → 37; z3 → 3 | 13234 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `5b` (block size and back symbol chosen by its probe), 683420 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 5-cell block. 324 end visits (10^6 to 10^6 steps); 315 kinds of change, top 10 cover 5%.

Blocks: `a = 10101`, `b = 01011`, `c = 01010`, `d = 01110`, `e = 01101`, `f = 11010`, `g = 11011`, `h = 10111`, `i = 11101`, `j = 10110`, `k = 10010`, `l = 01100`, `m = 11001`, `n = 00101`, `o = 11100`, `p = 11000`

Last tape: `h^1 e^1 d^1 i^1 k^1 i^1 a^1 g^1 j^1 b^1 j^1 h^1 d^1 m^1 e^1 d^1 i^1 g^1 j^1 b^1 j^1 h^1 d^1 i^1 g^1 h^1 d^1 i^1 g^1 h^1 d^1 i^1 g^1 h^1 d^1 i^1 g^1 h^1 d^1 i^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | R B→E | M b | at M: `a^*` → `∅` | x0 at M → x0 + 1 | 1166, 1236, 1306, … |
| 2 | 2 | L D→A | none | at N0: `h^* e^* d^* i^* k^* i^* a^* g^* j^* b^* j^* b^* j^*` → `i^* g^* b^* h^* l^* h^* e^* d^* i^* k^* f^* i^* g^* h^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 461 |
| 3 | 2 | L D→A | none | at N0: `h^* e^* d^* i^* k^* i^* a^* g^* j^* b^* j^* h^* d^* m^* d^* m^* d^* m^*` → `i^* g^* b^* h^* l^* h^* e^* d^* i^* k^* i^* a^* g^* j^* b^* h^* d^* i^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 637 |
| 4 | 2 | L E→D | none | at N0: `g^* j^* h^* d^* m^* d^* f^* i^* g^* n^* g^* b^* h^* l^* h^* l^* h^* l^* h^* l^* h^* l^* h^* l^*` → `h^* e^* d^* i^* k^* i^* a^* g^* j^* b^* j^* h^* d^* m^* d^* f^* i^* g^* h^* d^* i^* g^* h^* d^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 1575 |
| 5 | 1 | R B→E | M a | at M: `g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* h^* b^* c^*` → `a^* f^* g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^*` | x0 at M → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; … | 3776 |
| 6 | 1 | R E→A | none | at M: `g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^*` → `a^* f^* a^* f^* g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* i^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 7443 |
| 7 | 1 | R A→B | none | at M: `g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* i^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^*` → `a^* f^* a^* f^* g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* h^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; z11 → 1; … | 7271 |
| 8 | 1 | R B→E | M a | at M: `g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* h^* b^* c^*` → `a^* f^* g^* a^* b^* c^* a^* c^* a^* c^* a^* d^* a^* e^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^* a^* b^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* c^* a^* b^*` | x0 at M → x0 + 1; z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 1; z6 → 1; z7 → 1; z8 → 1; z9 → 1; z10 → 1; … | 3566 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA` and `python3 tools/ruledraft/deepview.py 1RB1RE_0LC1RF_---1LD_1LE0LD_1LA1LB_1RF0RA`.
