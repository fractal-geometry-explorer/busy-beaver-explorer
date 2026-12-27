# Draft rule table: `1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Sweeps rewrite a word over 1 and 10. At the left end a doubling chain (x ones -> 2x+12 per item 1^7 0, proved in Lean) makes giant blocks of ones; the rest of the word is not decoded. No halt in 1.92e14 steps (run-length accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 280 kinds of change, and the 10 most common cover 98% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 1% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (1 → 661 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (setting 4b, about 10^9 steps) gave too few end visits to compare.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 18430 of 18430 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 280 in 18428 consecutive same-side pairs; top 5 cover 98%, top 10 98%, kinds seen 3 or more times 99%. Cells not in repeated words: 2.2%.

Words: `a = 1`, `b = 10`, `c = 101111`, `d = 101111111010`, `e = 1110`, `f = 10111111`

Last tape (from the left): `a^5 0 b^9132 a^15435 0 b^2 a^15 0 a^5 010 a^7 010 a^3 0 b^4 a^3 010 a^5 0 b^2 a^5 0 a^11 0 a^5 010 a^7 010 a^3 0 b^4 e^4 10 a^3 0 a^9 010 e^3 10 a^3 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 18000 | L C→C | N2 b, N3 a |  | x0 at N2 → x0 + 2; x1 at N3 → x1 − 2 | 64, 92, 120, … |
| 2 | 32 | L C→C | N2 a | at N2: `∅` → `b^*` | x0 at N2 → x0 − 2; z0 → 2 | 36 |
| 3 | 19 | L C→C | N2 b, N3 a | at N5: `b^* a^* 0` → `∅` | x0 at N2 → x0 + y0 + 3; x1 at N3 → y1 | 148, 540, 624, … |
| 4 | 15 | L C→C | N5 a | at N2: `b^* a^* 0` → `a^* 0 b^*` | x0 at N5 → x0 − 2; z0 → 2·y0 + 5; z1 → 2 | 134, 254, 284, … |
| 5 | 14 | L C→C | none | at N2: `e^*` → `b^* a^* 0` | z0 → 3; z1 → 3 | 36 |
| 6 | 8 | L C→C | N2 e | at N2: `∅` → `b^*` | x0 at N2 → x0 − 1; z0 → 3 | 36 |
| 7 | 7 | L C→C | N0 a, N2 b, N3 a | at N2: `∅` → `a^* 0` | x0 at N0 → x0 − 4; x1 at N2 → x1 + 2; x2 at N3 → x2 − 2; z0 → 3 | 156, 408, 5448 |
| 8 | 7 | L C→C | N4 b | at N2: `a^* 0` → `∅` | x0 at N4 → x0 + 3 | 36 |
| 9 | 6 | L C→D | N0 a, N2 b, N3 e | at N0: `∅` → `b^*` | x0 at N0 → x0 − 2; x1 at N2 → x1 + 4; x2 at N3 → x2 − 2; z0 → 2 | 70, 196, 2716 |
| 10 | 5 | L C→C | none | at N2: `a^* 0` → `b^*` | z0 → 3 | 36 |

**Phase level, side L.** 40 phase starts (a change of a kind not seen in the last four), 27 kinds of change between consecutive starts, top 10 cover 56%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 8 | L C→C | N3 a, M a, M a | at M: `0 a^*` → `∅` | x0 at N3 → 2·x0 + 11; x1 at M → x1 + 10; x2 at M → x2 − 12 | 5726, 27326, 118910, … |
| 2 | 3 | L C→C | N2 b | at M: `010 a^* 010 a^*` → `∅` | x0 at N2 → x0 + 12 | 2916, 3588, 4260 |
| 3 | 2 | L C→C | N2 b | at N4: `0 b^* a^* 010 a^*` → `∅` | x0 at N2 → x0 + 18 | 648 |
| 4 | 2 | L C→C | N2 b | at N6: `010 a^* 010 a^*` → `∅` | x0 at N2 → x0 + 12 | 1572, 4932 |
| 5 | 2 | L C→C | N3 a | at M: `a^* 0` → `∅` | x0 at N3 → ? (Δ 48..96) | 5726, 27326 |
| 6 | 1 | L C→C | N3 a, F7 a, F5 b, F4 a | at N5: `b^* a^* 0 a^* 010` → `∅` | x0 at N3 → x0 + 36; x1 at F7 → x1 + 2; x2 at F5 → x2 + 2; x3 at F4 → x3 − 2 | 948 |

Accelerated run: too few events (setting 4b, 10^9 steps).

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA` and `python3 tools/ruledraft/deepview.py 1RB0RF_1LC0RC_0LD1LC_1RE1LB_1RF---_1LE1RA`.
