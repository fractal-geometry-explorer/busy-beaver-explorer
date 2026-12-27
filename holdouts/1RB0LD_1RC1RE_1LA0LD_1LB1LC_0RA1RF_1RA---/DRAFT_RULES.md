# Draft rule table: `1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The tape is a list of blocks (10)^n; each sweep sends a signal right that passes blocks of odd length and decrements the block after the first even one (a binary carry chain on the parities), the front block grows by 3, and an emptied block makes the list shift; exact item model run for 5e10 sweeps with no halt. Every sweep is one visit of 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD--- on the mirrored tape, so that machine's exact counter rule applies: no halt in 10^703 sweeps.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 59 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 3% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 22 kinds of change in 993 phases, a candidate phase map.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20466 visits (from step 574654). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 59 in 19998 consecutive same-side pairs; top 5 cover 99%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 10`

Last tape (from the left): `1 a^16637 0 a^5547 0 a^3717 0 a^10121 0 a^264 0 a^3123 0 a^320 0 a^266 0 a^10 0 a^242 0 a^394 0 a^174 0 a^50`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9979 | L C→C | N1 a, N3 a |  | x0 at N1 → x0 + 3; x1 at N3 → x1 − 1 | 30, 66, 102, … |
| 2 | 4981 | L C→C | N1 a, N5 a |  | x0 at N1 → x0 + 3; x1 at N5 → x1 − 1 | 762, 822, 834, … |
| 3 | 2479 | L C→C | N1 a, N7 a |  | x0 at N1 → x0 + 3; x1 at N7 → x1 − 1 | 2802, 2910, 3018, … |
| 4 | 2156 | L C→C | N1 a, M a |  | x0 at N1 → x0 + 3; x1 at M → x1 − 1 | 9930, 10134, 10338, … |
| 5 | 120 | L C→C | N1 a, F7 a |  | x0 at N1 → x0 + 3; x1 at F7 → x1 − 1 | 5178, 5334, 5382, … |
| 6 | 65 | L C→C | N1 a, F5 a |  | x0 at N1 → x0 + 3; x1 at F5 → x1 − 1 | 5526, 5922, 5946, … |
| 7 | 29 | L C→C | N1 a, F3 a |  | x0 at N1 → x0 + 3; x1 at F3 → x1 − 1 | 6174, 7734, 8514, … |
| 8 | 18 | L D→C | N0 a | at N0: `∅` → `1 a^* 0` | x0 at N0 → x0 − 2; z0 → 2 | 10 |
| 9 | 18 | L C→C | N1 a, N3 a, N5 a | at N4: `1` → `0` | x0 at N1 → x0 + 3; x1 at N3 → x1 + 1; x2 at N5 → x2 − 2 | 730, 802, 1882, … |
| 10 | 14 | L C→C | N1 a, N5 a, N7 a | at N6: `1` → `0` | x0 at N1 → x0 + 3; x1 at N5 → x1 + 1; x2 at N7 → x2 − 2 | 2746, 3430, 3778, … |

**Phase level, side L.** 4958 phase starts (a change of a kind not seen in the last four), 40 kinds of change between consecutive starts, top 10 cover 99%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2474 | L C→C | N1 a, N3 a, N5 a, N7 a |  | x0 at N1 → ? (Δ -8280..12); x1 at N3 → ? (Δ -2..8314); x2 at N5 → ? (Δ -5..-1); x3 at N7 → ? (Δ -2..-1) | 4692, 5208, 5520, … |
| 2 | 2156 | L C→C | N1 a, N3 a, N5 a, M a |  | x0 at N1 → x0 + 12; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 − 1 | 12900, 13920, 14940, … |
| 3 | 120 | L C→C | N1 a, N3 a, N5 a, F7 a |  | x0 at N1 → x0 + 12; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at F7 → x3 − 1 | 8364, 8616, 8664, … |
| 4 | 65 | L C→C | N1 a, N3 a, N5 a, F5 a |  | x0 at N1 → x0 + 12; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at F5 → x3 − 1 | 10944, 11232, 11724, … |
| 5 | 29 | L C→C | N1 a, N3 a, N5 a, F3 a |  | x0 at N1 → x0 + 12; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at F3 → x3 − 1 | 9960, 14004, 14328, … |
| 6 | 13 | L C→C | N1 a, N3 a, N5 a, M a, M a | at M: `1` → `0` | x0 at N1 → x0 + 12; x1 at N3 → x1 − 2; x2 at N5 → x2 − 1; x3 at M → x3 + 1; x4 at M → x4 − 2 | 27172, 40108, 44956, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 217508 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 27 kinds of change, top 10 cover 100%.

Blocks: `a = 01`, `b = 00`, `c = 10`, `d = 11`

Last tape: `a^5483 b^1 c^472 a^5342 b^1 c^10932 a^669 b^1 c^3326 a^420 b^1 c^318 a^34 b^1 c^255 a^400 b^1 c^176 d^1 a^53 c^2`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1999 | L D→D | N0 a, N2 c |  | x0 at N0 → x0 + 3; x1 at N2 → x1 − 1 | 30, 66, 102, … |
| 2 | 998 | L D→D | N0 a, N3 a |  | x0 at N0 → x0 + 3; x1 at N3 → x1 − 1 | 8394, 8454, 8514, … |
| 3 | 497 | L D→D | N0 a, N5 c |  | x0 at N0 → x0 + 3; x1 at N5 → x1 − 1 | 43266, 43374, 43482, … |
| 4 | 247 | L D→D | N0 a, N6 a |  | x0 at N0 → x0 + 3; x1 at N6 → x1 − 1 | 87234, 87438, 87642, … |
| 5 | 154 | L D→D | N0 a, M c |  | x0 at N0 → x0 + 3; x1 at M → x1 − 1 | 108654, 109050, 109446, … |
| 6 | 66 | L D→D | N0 a, M a |  | x0 at N0 → x0 + 3; x1 at M → x1 − 1 | 111942, 112722, 113502, … |
| 7 | 9 | L D→D | N0 a, F7 a |  | x0 at N0 → x0 + 3; x1 at F7 → x1 − 1 | 114630, 123882, 126966, … |
| 8 | 4 | L D→D | N0 a, F5 c |  | x0 at N0 → x0 + 3; x1 at F5 → x1 − 1 | 125706, 131862, 137370, … |

**Phase level, side L.** 994 phase starts, 22 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 495 | L D→D | N0 a, N2 c, N3 a, N5 c |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at N5 → x3 − 1 | 52032, 52548, 53064, … |
| 2 | 246 | L D→D | N0 a, N2 c, N3 a, N6 a |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at N6 → x3 − 1 | 119760, 120780, 121800, … |
| 3 | 154 | L D→D | N0 a, N2 c, N3 a, M c |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at M → x3 − 1 | 125976, 128004, 130032, … |
| 4 | 66 | L D→D | N0 a, N2 c, N3 a, M a |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at M → x3 − 1 | 149304, 153348, 157392, … |
| 5 | 9 | L D→D | N0 a, N2 c, N3 a, F7 a |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at F7 → x3 − 1 | 164076, 177300, 180216, … |
| 6 | 4 | L D→D | N0 a, N2 c, N3 a, F5 c |  | x0 at N0 → x0 + 12; x1 at N2 → x1 − 2; x2 at N3 → x2 − 1; x3 at F5 → x3 − 1 | 172392, 185628, 264516, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---` and `python3 tools/ruledraft/deepview.py 1RB0LD_1RC1RE_1LA0LD_1LB1LC_0RA1RF_1RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 5 rules, each for every value of its variables and any tape beyond its window; together they apply to 50 of the 19998 observed consecutive visits.

- `visit_L_1` (18 visits): `0^inf D> (10)^v0+2 1 R` → `0^inf C> 1 1 0 1 0 0 (10)^v0 1 R`
- `visit_L_2` (14 visits): `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 (1010)^v3 1 1 0 1 0 1 0 1 0 1 0 (1010)^v5 1 R` → `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v3 0 1 0 1 0 1 0 (1010)^v5 1 R`
- `visit_L_3` (3 visits): `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 (1010)^v3 1 1 0 1 0 1 0 1 0 1 0 (1010)^v5 0 R` → `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v3 0 1 0 1 0 1 0 (1010)^v5 0 R`
- `visit_L_4` (12 visits): `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v3 0 1 0 1 0 1 0 1 0 (1010)^v5 1 1 0 1 0 1 0 1 0 1 0 (1010)^v7 1 R` → `0^inf C> 1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v1 0 1 0 1 0 1 0 1 0 1 0 (1010)^v3 0 1 0 1 0 1 0 1 0 1 0 (1010)^v5 0 1 0 1 0 1 0 (1010)^v7 1 R`
- `visit_L_11` (3 visits): `0^inf C> 1 (1010)^v1 1 0 1 0 1 0 1 0 0 1 0 0 (1010)^v3 1 0 1 0 1 0 1 0 R` → `0^inf C> 1 (1010)^v1 1 0 1 0 1 0 1 0 1 0 1 0 1 0 0 0 (1010)^v3 1 0 1 0 1 0 1 0 R`

Visit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 heartbeats): `visit_L_10`, `visit_L_6`, `visit_L_7`, `visit_L_8`, `visit_L_9`, `visit_L_5`.
