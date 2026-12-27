# Draft rule table: `1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F09. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A growing list of frozen blocks: the last block of the tape grows by a factor of about 1.4 per sweep while the earlier blocks stay fixed, and from time to time a new level with a new word starts; the map and halting condition are not yet known. Accelerated run: no halt in 6.93e22 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 58 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 10% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 4b) reached about 10^16 steps; between its phase starts there are 13 kinds of change in 13 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 22021 visits (from step 7849587). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 58 in 19998 consecutive same-side pairs; top 5 cover 89%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 1110`, `b = 1`

Last tape (from the left): `a^6 00 a^183 b^2 010 a^633 b^2 010 a^2454 00 a^5534 10 b^3`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3996 | R D→A | none | at N0: `∅` → `0 b^*` | z0 → 3 | 14 |
| 2 | 3474 | R A→A | N5 a, N2 b | at N1: `0 b^*` → `∅` | x0 at N5 → x0 + 1; x1 at N2 → x1 + 1 | 59, 75, 91, … |
| 3 | 3470 | R A→A | N3 a, N1 a, N0 b | at N0: `∅` → `010 b^*` | x0 at N3 → x0 + 1; x1 at N1 → x1 − 2; x2 at N0 → x2 − 1; z0 → 3 | 95, 111, 127, … |
| 4 | 3468 | R A→D | N4 a, N2 a, N0 b | at N1: `10` → `∅` | x0 at N4 → x0 + 2; x1 at N2 → x1 − 1; x2 at N0 → x2 − 1 | 121, 153, 185, … |
| 5 | 3467 | R A→A | N5 a, N3 a | at N2: `b^* 010` → `10` | x0 at N5 → x0 + 3; x1 at N3 → x1 − 2 | 235, 283, 331, … |
| 6 | 450 | R A→A | F5 a, N6 a, N3 a, N2 b | at N1: `0 b^*` → `∅` | x0 at F5 → x0 + 2; x1 at N6 → x1 − 2; x2 at N3 → x2 + 1; x3 at N2 → x3 + 1 | 1995, 2411, 2827, … |
| 7 | 450 | R A→A | N6 a, N4 a, N1 a, N0 b | at N0: `∅` → `010 b^*` | x0 at N6 → x0 + 2; x1 at N4 → x1 − 2; x2 at N1 → x2 − 1; x3 at N0 → x3 − 1; z0 → 3 | 1951, 2367, 2783, … |
| 8 | 446 | R A→D | N7 a, N5 a, N2 a, N0 b | at N1: `10` → `∅` | x0 at N7 → x0 + 4; x1 at N5 → x1 − 4; x2 at N2 → x2 + 1; x3 at N0 → x3 − 1 | 4137, 4969, 5801, … |
| 9 | 444 | R A→A | F5 a, N6 a, N3 a | at N2: `b^* 010` → `10` | x0 at F5 → x0 + 6; x1 at N6 → x1 − 6; x2 at N3 → x2 + 1 | 6667, 7915, 9163, … |
| 10 | 63 | R A→A | F0 a, F2 a, N3 a, N2 b | at N1: `0 b^*` → `∅` | x0 at F0 → x0 + 4; x1 at F2 → x1 − 4; x2 at N3 → x2 + 1; x3 at N2 → x3 + 1 | 21243, 23003, 23323, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `4b` (block size and back symbol chosen by its probe), 1403221 macro steps, about 10^16 machine steps, ended by budget. Each token is a run of one 4-cell block. 805 end visits (10^11 to 10^16 steps); 183 kinds of change, top 10 cover 61%.

Blocks: `a = 0011`, `b = 1011`, `c = 1000`, `d = 1110`, `e = 1101`, `f = 0111`, `g = 0001`, `h = 1010`, `i = 0110`, `j = 0101`, `k = 1100`, `l = 0100`, `m = 1001`, `n = 0010`, `o = 0000`, `p = 1111`

Last tape: `d^6 a^1 b^183 j^1 e^633 h^1 d^35019 a^1 b^5211 j^1 e^8119 h^1 d^92799 e^1 f^5890877 i^1 b^1188874 j^1 e^19851057 h^1 d^10527319 e^1 j^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 168 | R D→C | F6 d, M b, N2 d | at N1: `e^* j^*` → `∅` | x0 at F6 → x0 + 320; x1 at M → x1 − 320; x2 at N2 → x2 + 3 | 7467304642, 7469598242, 7471891842, … |
| 2 | 167 | R C→D | F6 d, M b, N0 d | at N0: `∅` → `e^* j^*` | x0 at F6 → x0 + 128; x1 at M → x1 − 128; x2 at N0 → x2 − 1; z0 → 1; z1 → 1 | 2987380634, 2988298074, 2989215514, … |
| 3 | 89 | R A→A | F7 b, M d, N0 b |  | x0 at F7 → x0 + 448; x1 at M → x1 − 448; x2 at N0 → x2 + 2 | 10946699820, 10949910860, 10953121900, … |
| 4 | 15 | R D→D | N3 f | at N0: `j^*` → `∅` | x0 at N3 → x0 + 2 | 56, 88, 120, … |
| 5 | 10 | R B→D | N6 f, N4 e | at N0: `∅` → `j^*` | x0 at N6 → x0 + 4; x1 at N4 → x1 − 4; z0 → 1 | 5434316, 9100700, 14777884, … |
| 6 | 9 | R D→D | N7 e, N5 f, N1 e | at N0: `j^*` → `∅` | x0 at N7 → ? (Δ 8..8100); x1 at N5 → ? (Δ -8100..-8); x2 at N1 → ? (Δ 2..580) | 7704872, 856868776, 856872296, … |
| 7 | 9 | R D→D | F6 d, M b, N1 e | at N0: `j^*` → `∅` | x0 at F6 → ? (no small affine law); x1 at M → ? (no small affine law); x2 at N1 → ? (no small affine law) | 924143400, 924372712, 924602024, … |
| 8 | 8 | R D→D | N5 d, N3 b, N1 e | at N0: `j^*` → `∅` | x0 at N5 → ? (Δ 4..1188856); x1 at N3 → ? (Δ -1188856..-4); x2 at N1 → ? (Δ 2..169838) | 6687048, 91136343716, 144519901024, … |

**Phase level, side R.** 14 phase starts, 13 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R D→D | F1 b, F3 d, N6 e, N2 b, N0 e | at N5: `k^* f^* i^*` → `h^* d^* a^*` | x0 at F1 → x0 + 16; x1 at F3 → x1 − 16; x2 at N6 → x2 + 8084; x3 at N2 → x3 − 19; x4 at N0 → x4 + 580; z0 → 1; z1 → 18; z2 → 1 | 7304868392 |
| 2 | 1 | R D→D | F1 b, F3 d, N4 d | at N3: `a^* b^* j^* e^*` → `e^* f^* g^* e^* j^*` | x0 at F1 → x0 + 80; x1 at F3 → x1 − 80; x2 at N4 → x2 + 92767; z0 → 1; z1 → 10; z2 → 1; z3 → 36674; z4 → 1 | 91182260424 |
| 3 | 1 | R D→D | F1 b, F3 d, F7 b | at M: `j^* e^* h^* d^* e^* f^* g^* e^*` → `c^* d^* e^* f^* i^* b^* j^* e^* h^* d^* e^* f^*` | x0 at F1 → x0 − 104; x1 at F3 → x1 + 104; x2 at F7 → x2 − 39996; z0 → 1; z1 → 39995; z2 → 1; z3 → 8119; z4 → 1; z5 → 92794; z6 → 1; z7 → 5890877; z8 → 1; … | 724181955253872 |
| 4 | 1 | R D→B | F1 b, F3 d, F7 b | at M: `c^* d^* e^* f^* i^* b^* j^* e^* h^* d^* e^* f^* j^*` → `j^* e^* k^* f^* i^* b^* j^* e^* h^* d^* e^* f^*` | x0 at F1 → x0 + 8; x1 at F3 → x1 − 8; x2 at F7 → x2 + 39996; z0 → 1; z1 → 145; z2 → 1; z3 → 7973; z4 → 1; z5 → 92794; z6 → 1; z7 → 5890877; z8 → 1; … | 552935147636 |
| 5 | 1 | R B→D | none | at F0: `a^* b^* c^* d^* e^* f^* i^* b^* j^* e^* k^* f^* i^* b^* j^* e^* h^* d^* e^* f^*` → `d^* a^* b^* j^* e^* h^* d^* a^* b^* j^* e^* h^* d^* e^* f^* i^* b^* j^* e^* j^*` | z0 → 6; z1 → 1; z2 → 183; z3 → 1; z4 → 633; z5 → 1; z6 → 303; z7 → 1; z8 → 39927; z9 → 1; z10 → 8119; z11 → 1; … | 363912568556560 |
| 6 | 1 | R D→D | F0 d, F2 b, F6 d | at F7: `a^* b^* j^* e^* h^* d^* e^* f^* i^* b^* j^* e^* j^*` → `e^* f^* g^* e^* h^* d^* e^* f^* i^* b^* j^* e^*` | x0 at F0 → x0 + 8; x1 at F2 → x1 − 8; x2 at F6 → x2 + 39927; z0 → 1; z1 → 116; z2 → 1; z3 → 8003; z4 → 1; z5 → 92794; z6 → 1; z7 → 5890876; z8 → 1; … | 567886580300 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---` and `python3 tools/ruledraft/deepview.py 1RB0LC_0RC0RF_1RD0LE_1LA1RA_1LC1RB_0RB---`.
