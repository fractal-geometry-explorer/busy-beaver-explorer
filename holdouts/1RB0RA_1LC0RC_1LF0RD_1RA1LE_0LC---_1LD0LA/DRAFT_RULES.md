# Draft rule table: `1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F08. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Bouncer growing to the left over blocks of 011 with short separators that count like the digits of an odometer: the first three digits are exactly periodic (8, 16 and 64 sweeps), the higher ones irregular. Open.

**Why a rule table is or is not there yet.** 30% of the tape is not covered by repeated words of up to 12 cells, so the word view itself does not fit: the structure, if any, is in longer or irregular words. A visit often changes the tape far from the end the head came from (97% of visits change a word in the far half; median 5 words changed, 90th percentile 2325): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The number of words on the tape keeps growing (1 → 15130 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 3b) reached about 10^8 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 6244 of 12931 visits (from step 1). **Verdict: no-words** (the tape is not made of short repeated words). Kinds: 3183 in 6242 consecutive same-side pairs; top 5 cover 48%, top 10 48%, kinds seen 3 or more times 49%. Cells not in repeated words: 30.1%.

Words: `a = 101`, `b = 010`, `c = 1`, `d = 110110111`, `e = 1101101`, `f = 1101101101`

Last tape (from the left): `c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 c^2 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 737 | L F→F | M c | at M: `f^* 10` → `c^* 0 c^* 0 c^* 0 c^* 0 c^* 0 a^*` | x0 at M → x0 − 1; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2; z5 → 4 | 204, 284, 364, … |
| 2 | 737 | L F→F | M c | at M: `f^* a^* 0` → `c^* 0 f^* a^*` | x0 at M → x0 + 2; z0 → 2; z1 → 2; z2 → 2 | 276, 356, 436, … |
| 3 | 737 | L F→F | M a | at M: `f^*` → `c^* 0 c^* 0 c^* 0 c^* 0 c^* 0` | x0 at M → x0 + 3; z0 → 2; z1 → 2; z2 → 2; z3 → 2; z4 → 2 | 244, 324, 404, … |
| 4 | 736 | L F→F | M c | at M: `a^*` → `c^* 0 c^* 0 c^* 0 c^* 0 c^* 0` | x0 at M → x0 + 1; z0 → 2; z1 → 5; z2 → 2; z3 → 2; z4 → 2 | 258, 338, 418, … |
| 5 | 25 | R A→B | N1 b | at N0: `01` → `0 c^* 00 c^*` | x0 at N1 → x0 − 1; z0 → 2; z1 → 2 | 12 |
| 6 | 12 | R A→B | none | at N0: `001` → `100 c^*` | z0 → 2 | 12 |
| 7 | 9 | R B→A | N4 b | at N3: `10 b^* 0 c^*` → `0 b^* 01` | x0 at N4 → x0 − 1; z0 → y0 + 2 | 49, 69, 89, … |
| 8 | 7 | R B→D | none | at N3: `0 b^* 100 c^*` → `00100 b^* 01` | z0 → 2 | 19 |
| 9 | 7 | R B→D | none | at N3: `000 b^* 0 c^*` → `10 b^* 01` | z0 → y0 + 1 | 33, 53, 93 |
| 10 | 6 | R D→A | N3 b | at N2: `10 b^* 01` → `0 b^* 0 c^*` | x0 at N3 → x0 − 1; z0 → y0 + 1; z1 → 2 | 44, 64, 104 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 260954 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 3-cell block. 4000 end visits (10^7 to 10^8 steps); 345 kinds of change, top 10 cover 66%.

Blocks: `a = 100`, `b = 000`, `c = 101`, `d = 001`, `e = 010`, `f = 110`, `g = 111`, `h = 011`

Last tape: `a^6155 b^1 a^3 c^1 d^1548 b^1 a^4 e^22 d^3 b^1 a^341 e^4 d^52 b^1 d^31 b^1 a^39 e^14 a^38 e^14 a^22 b^1 a^9 c^1 d^23 e^5 d^5 b^1 a^3 e^7`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 330 | L F→C | N1 f | at N0: `c^*` → `h^* e^*` | x0 at N1 → x0 − 1; z0 → y0 + 1; z1 → 1 | 21963, 22083, 22203, … |
| 2 | 330 | L C→A | none | at N0: `h^* e^*` → `e^* f^* g^*` | z0 → 1; z1 → y0; z2 → 1 | 21973, 22093, 22213, … |
| 3 | 330 | L C→A | none | at N0: `h^*` → `e^* f^*` | z0 → 1; z1 → y0 | 21999, 22119, 22239, … |
| 4 | 330 | L A→F | N2 c | at N0: `e^* f^*` → `c^* g^*` | x0 at N2 → x0 − 1; z0 → y1 + 3; z1 → 1 | 22024, 22144, 22264, … |
| 5 | 330 | L A→F | none | at N0: `e^* f^* g^*` → `c^*` | z0 → y1 + 4 | 22050, 22170, 22290, … |
| 6 | 330 | L F→C | N1 h | at N0: `c^*` → `h^* g^*` | x0 at N1 → x0 − 1; z0 → y0 + 1; z1 → 1 | 22057, 22177, 22297, … |
| 7 | 165 | L A→F | N6 c | at N0: `e^* f^* g^* f^* g^* h^*` → `c^* f^* c^* g^*` | x0 at N6 → x0 − 1; z0 → y1 + 2; z1 → 5; z2 → 1/4·y1 + 11; z3 → 1 | 33296, 33656, 34016, … |
| 8 | 165 | L F→C | N2 c | at N0: `c^* f^*` → `h^* c^* g^*` | x0 at N2 → x0 − 1; z0 → 4·x0 − 41; z1 → 5; z2 → 1 | 22035, 22275, 22515, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA` and `python3 tools/ruledraft/deepview.py 1RB0RA_1LC0RC_1LF0RD_1RA1LE_0LC---_1LD0LA`.
