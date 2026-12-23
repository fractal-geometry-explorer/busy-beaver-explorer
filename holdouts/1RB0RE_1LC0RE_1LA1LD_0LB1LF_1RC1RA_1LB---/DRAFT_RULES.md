# Draft rule table: `1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of blocks of ones that are rewritten as copies of 10 and back on each sweep; between visits to the left end block i shrinks by about 2^(i+2), a base-2 counter on block lengths with irregular refills.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 59 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 3% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 18 kinds of change in 993 phases, a candidate phase map, and 4 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20466 visits (from step 574841). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 59 in 19998 consecutive same-side pairs; top 5 cover 99%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `a^52 0 a^174 0 a^394 0 a^242 0 a^10 0 a^266 0 a^320 0 a^3123 0 a^264 0 a^10121 0 a^3717 0 a^5547 0 a^16637 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9979 | R A→A | N3 a, N1 a |  | x0 at N3 → x0 − 1; x1 at N1 → x1 + 3 | 30, 66, 102, … |
| 2 | 4981 | R A→A | N5 a, N1 a |  | x0 at N5 → x0 − 1; x1 at N1 → x1 + 3 | 762, 822, 834, … |
| 3 | 2479 | R A→A | N7 a, N1 a |  | x0 at N7 → x0 − 1; x1 at N1 → x1 + 3 | 2802, 2910, 3018, … |
| 4 | 2156 | R A→A | M a, N1 a |  | x0 at M → x0 − 1; x1 at N1 → x1 + 3 | 9930, 10134, 10338, … |
| 5 | 120 | R A→A | F7 a, N1 a |  | x0 at F7 → x0 − 1; x1 at N1 → x1 + 3 | 5178, 5334, 5382, … |
| 6 | 65 | R A→A | F5 a, N1 a |  | x0 at F5 → x0 − 1; x1 at N1 → x1 + 3 | 5526, 5922, 5946, … |
| 7 | 29 | R A→A | F3 a, N1 a |  | x0 at F3 → x0 − 1; x1 at N1 → x1 + 3 | 6174, 7734, 8514, … |
| 8 | 18 | R E→A | N0 a | at N0: `∅` → `0 a^* 1` | x0 at N0 → x0 − 2; z0 → 2 | 10 |
| 9 | 18 | R A→A | N5 a, N3 a, N1 a | at N4: `1` → `0` | x0 at N5 → x0 − 2; x1 at N3 → x1 + 1; x2 at N1 → x2 + 3 | 730, 802, 1882, … |
| 10 | 14 | R A→A | N7 a, N5 a, N1 a | at N6: `1` → `0` | x0 at N7 → x0 − 2; x1 at N5 → x1 + 1; x2 at N1 → x2 + 3 | 2746, 3430, 3778, … |

**Phase level, side R.** 4958 phase starts (a change of a kind not seen in the last four), 40 kinds of change between consecutive starts, top 10 cover 99%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2474 | R A→A | N7 a, N5 a, N3 a, N1 a |  | x0 at N7 → ? (Δ -2..-1); x1 at N5 → ? (Δ -5..-1); x2 at N3 → ? (Δ -2..8314); x3 at N1 → ? (Δ -8280..12) | 4692, 5208, 5520, … |
| 2 | 2156 | R A→A | M a, N5 a, N3 a, N1 a |  | x0 at M → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 12900, 13920, 14940, … |
| 3 | 120 | R A→A | F7 a, N5 a, N3 a, N1 a |  | x0 at F7 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 8364, 8616, 8664, … |
| 4 | 65 | R A→A | F5 a, N5 a, N3 a, N1 a |  | x0 at F5 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 10944, 11232, 11724, … |
| 5 | 29 | R A→A | F3 a, N5 a, N3 a, N1 a |  | x0 at F3 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 9960, 14004, 14328, … |
| 6 | 13 | R A→A | M a, M a, N5 a, N3 a, N1 a | at M: `1` → `0` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at N5 → x2 − 1; x3 at N3 → x3 − 2; x4 at N1 → x4 + 12 | 27172, 40108, 44956, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 247561 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 26 kinds of change, top 10 cover 100%.

Blocks: `a = 01`, `b = 10`, `c = 11`, `d = 00`

Last tape: `a^1 d^1 b^53 a^177 d^1 b^398 a^251 d^1 b^28 a^302 d^1 b^391 a^3265 d^1 b^550 a^10692 d^1 b^4860 a^7833 d^1 b^2924`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1997 | R E→E | N2 a, N0 b |  | x0 at N2 → x0 − 1; x1 at N0 → x1 + 3 | 30, 66, 102, … |
| 2 | 997 | R E→E | N3 b, N0 b |  | x0 at N3 → x0 − 1; x1 at N0 → x1 + 3 | 8394, 8454, 8514, … |
| 3 | 499 | R E→E | N5 a, N0 b |  | x0 at N5 → x0 − 1; x1 at N0 → x1 + 3 | 43266, 43374, 43482, … |
| 4 | 248 | R E→E | N6 b, N0 b |  | x0 at N6 → x0 − 1; x1 at N0 → x1 + 3 | 110382, 110586, 110790, … |
| 5 | 156 | R E→E | M a, N0 b |  | x0 at M → x0 − 1; x1 at N0 → x1 + 3 | 115374, 115770, 116166, … |
| 6 | 70 | R E→E | M b, N0 b |  | x0 at M → x0 − 1; x1 at N0 → x1 + 3 | 135462, 136242, 136254, … |
| 7 | 6 | R E→E | F6 a, N0 b |  | x0 at F6 → x0 − 1; x1 at N0 → x1 + 3 | 150810, 156966, 163122, … |
| 8 | 3 | R E→E | F7 b, N0 b |  | x0 at F7 → x0 − 1; x1 at N0 → x1 + 3 | 138654, 142866, 145950 |

**Phase level, side R.** 994 phase starts, 18 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 496 | R E→E | N5 a, N3 b, N2 a, N0 b |  | x0 at N5 → ? (Δ -2..-1); x1 at N3 → ? (Δ -5..-1); x2 at N2 → ? (Δ -2..8314); x3 at N0 → ? (Δ -8280..12) | 52032, 52548, 53064, … |
| 2 | 247 | R E→E | N6 b, N3 b, N2 a, N0 b |  | x0 at N6 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 119760, 120780, 121800, … |
| 3 | 156 | R E→E | M a, N3 b, N2 a, N0 b |  | x0 at M → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 125976, 128004, 130032, … |
| 4 | 70 | R E→E | M b, N3 b, N2 a, N0 b |  | x0 at M → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 149304, 153348, 157392, … |
| 5 | 6 | R E→E | F6 a, N3 b, N2 a, N0 b |  | x0 at F6 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 204660, 236928, 245076, … |
| 6 | 3 | R E→E | F7 b, N3 b, N2 a, N0 b |  | x0 at F7 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 164076, 180216, 193440 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---` and `python3 tools/ruledraft/deepview.py 1RB0RE_1LC0RE_1LA1LD_0LB1LF_1RC1RA_1LB---`.

Visit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 heartbeats): `visit_R_1`, `visit_R_10`, `visit_R_11`, `visit_R_2`, `visit_R_3`, `visit_R_4`, `visit_R_5`, `visit_R_6`, `visit_R_7`, `visit_R_8`, `visit_R_9`.
