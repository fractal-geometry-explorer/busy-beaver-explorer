# Draft rule table: `1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Two sweeps that rewrite a couple of cells at a time (proved in Lean); it can halt only where a left sweep of the wrong parity reaches the left end, which is (111110)^n. Phases at the right end double P or restart it, depending on the first stopper in the irregular tape left of the block. Open. Accelerated run: no halt in 1.84e14 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 461 kinds of change, and the 10 most common cover 97% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 2% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (1 → 724 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 2) reached about 10^6 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 18121 of 18121 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 461 in 18119 consecutive same-side pairs; top 5 cover 97%, top 10 97%, kinds seen 3 or more times 98%. Cells not in repeated words: 2.2%.

Words: `a = 1`, `b = 10`, `c = 101111`, `d = 101011`, `e = 1011`, `f = 11111110`, `g = 1110111111`

Last tape (from the left): `a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 a^5 0 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 17392 | R E→E | N3 a, N1 b |  | x0 at N3 → x0 − 2; x1 at N1 → x1 + 2 | 64, 92, 120, … |
| 2 | 51 | R E→E | none | at N2: `a^* 0` → `b^*` | z0 → 3 | 36 |
| 3 | 40 | R E→E | N2 a | at N0: `∅` → `b^*` | x0 at N2 → x0 − 2; z0 → 2 | 36 |
| 4 | 38 | R E→E | N4 b, N3 a | at N2: `0 b^* a^*` → `∅` | x0 at N4 → x0 + y0 + 3; x1 at N3 → x1 + 2 | 148, 288, 428, … |
| 5 | 28 | R E→F | none | at N5: `a^* 0 a^* 0 b^* a^*` → `b^* a^* 0101` | z0 → y2 + 4; z1 → 3 | 70, 126, 168, … |
| 6 | 20 | R E→E | N3 b, N2 a | at N1: `0 a^*` → `∅` | x0 at N3 → x0 + 3; x1 at N2 → x1 + 2 | 36 |
| 7 | 18 | R E→E | N1 b | at N3: `a^* 0` → `∅` | x0 at N1 → x0 + 3 | 148, 232, 288, … |
| 8 | 16 | R E→E | N3 a, N1 b, N0 a | at N0: `∅` → `0 a^*` | x0 at N3 → x0 − 2; x1 at N1 → x1 + 2; x2 at N0 → x2 − 6; z0 → 5 | 156, 268, 408, … |
| 9 | 13 | R E→E | N0 a | at N2: `∅` → `b^* a^* 0` | x0 at N0 → x0 − 8; z0 → 3; z1 → 3 | 52 |
| 10 | 11 | R E→E | none | at M: `a^* 0 a^* 0 b^* a^* 0 b^*` → `b^* a^* 0` | z0 → 7; z1 → 11 | 92 |

**Phase level, side R.** 42 phase starts (a change of a kind not seen in the last four), 32 kinds of change between consecutive starts, top 10 cover 46%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9 | R E→E | N7 f, N3 a |  | x0 at N7 → x0 − 1; x1 at N3 → 2·x1 + 11 | 5726, 27326, 118910, … |
| 2 | 2 | R E→E | N1 b | at N7: `010 a^* 0 b^* a^*` → `∅` | x0 at N1 → x0 + 18 | 648 |
| 3 | 1 | R E→E | M a, N4 b, N3 a | at M: `e^* b^* a^* 0 a^* 0 a^* 0 b^* a^* 0 b^* a^* 010 a^* 0 a^* 0 b^* a^* 0 b^*` → `a^* 0 b^* a^* 0 b^* a^* 010 a^* 0 b^* a^* 0 b^* a^* 010 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` | x0 at M → x0 − 2; x1 at N4 → x1 + 5; x2 at N3 → x2 − 20; z0 → 5; z1 → 3; z2 → 3; z3 → 3; z4 → 7; z5 → 7; z6 → 6; z7 → 17; z8 → 3; … | 5298 |
| 4 | 1 | R E→E | N4 b, N3 a | at M: `b^* a^* 0 b^* a^* 010 a^* 0 b^* a^* 0 b^* a^* 010 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0` → `a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 b^* a^* 0 b^* a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 010 a^* 010 a^* 0 a^* 0 b^* a^* 0 a^* 0 a^* 010 a^* 0 e^* a^* 0 a^* 0 a^* 0 e^* a^* 0 a^* 0 e^* a^* 0 e^* a^* 0 a^* 0 e^* a^* 010 a^* 0 b^* a^* 0 b^*` | x0 at N4 → x0 − 5; x1 at N3 → x1 + 20; z0 → 5; z1 → 5; z2 → 5; z3 → 5; z4 → 5; z5 → 5; z6 → 5; z7 → 5; z8 → 5; z9 → 5; … | 26346 |
| 5 | 1 | R E→E | N4 b, N3 a | at M: `b^* a^* 0 b^* a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 010 a^* 010 a^* 0 a^* 0 b^* a^* 0 a^* 0 a^* 010 a^* 0 e^* a^* 0 a^* 0 a^* 0 e^* a^* 0 a^* 0 e^* a^* 0 e^* a^* 0 a^* 0 e^* a^* 010 a^* 0 b^* a^* 0 b^*` → `a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 c^* d^* b^* a^* 010 a^* 0 b^* a^* 0 b^* a^* 0 a^* 010 a^* 010 a^* 0 e^* a^* 0 b^* a^* 0 a^* 0 a^* 0 e^* a^* 010 a^* 0 e^* a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 0` | x0 at N4 → x0 + 5; x1 at N3 → x1 − 20; z0 → 5; z1 → 5; z2 → 5; z3 → 5; z4 → 5; z5 → 3; z6 → 11; z7 → 3; z8 → 3; z9 → 3; … | 16086 |
| 6 | 1 | R E→E | M a, M a, M a | at M: `a^* 0 a^* 0 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 c^* d^* b^* a^* 010 a^* 0 b^* a^* 0 b^* a^* 0 a^* 010 a^* 010 a^* 0 e^* a^* 0 b^* a^* 0 a^* 0 a^* 0 e^* a^* 010 a^* 0 e^* a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 010 a^* 0 b^*` → `c^* a^* 0 a^* 010 a^* 010 a^* 0 b^* a^* 0 a^* 0 b^* a^* 0 a^* 0 b^* a^* 0 a^* 010 a^* 0 b^* a^* 0 a^* 0 e^* a^* 0 b^* a^* 0 e^* b^* a^* 0 b^* a^* 0 a^* 0 a^* 0 e^* a^* 0 b^* a^* 0 b^* a^* 0 a^* 0 b^* a^* 010 a^* 010 a^* 0 a^* 0 b^* a^* 010 a^* 010 a^* 0 a^* 0 b^* a^* 010 a^* 0 b^* a^* 0 a^* 0 a^* 0 a^* 0` | x0 at M → x0 + 2; x1 at M → x1 − 4; x2 at M → x2 − 8; z0 → 2; z1 → 3; z2 → 11; z3 → 3; z4 → 3; z5 → 2; z6 → 3; z7 → 9; z8 → 2; … | 4196 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2` (block size and back symbol chosen by its probe), 766777 macro steps, about 10^6 machine steps, ended by budget. Each token is a run of one 2-cell block. 719 end visits (10^6 to 10^6 steps); 3 kinds of change, top 10 cover 100%.

Blocks: `a = 01`, `b = 11`

Last tape: `a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 a^1 b^2 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 716 | R E→E | N2 b, N1 a |  | x0 at N2 → x0 − 1; x1 at N1 → x1 + 2 | 36, 64, 92, … |
| 2 | 1 | R E→E | N3 a, N2 b | at N1: `a^* b^*` → `∅` | x0 at N3 → x0 + 759; x1 at N2 → x1 + 1 | 10620 |
| 3 | 1 | R E→E | N4 b, N3 a, N2 b, N1 a |  | x0 at N4 → x0 − 1; x1 at N3 → x1 + 2; x2 at N2 → x2 + 761; x3 at N1 → x3 − 761 | 3854 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD` and `python3 tools/ruledraft/deepview.py 1RB1LC_1LA---_1LD0LA_1RE0LE_0RF1RE_1LB1RD`.
