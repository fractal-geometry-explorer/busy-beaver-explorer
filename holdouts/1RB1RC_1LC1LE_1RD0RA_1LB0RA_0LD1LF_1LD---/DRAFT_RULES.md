# Draft rule table: `1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F06. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A list of counters (10)^c run as a binary odometer: each visit the last counter gains 3 and a parity-ruled carry takes 1 from another, the tail rebuilt when the carry runs off the list or into an emptied counter; Lean proves every ordinary visit for every list, and an exact closed-form run reaches 10^1757 visits without a halt, which would need a counter of exactly 1 beside an emptied one.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 59 kinds of change, and the 10 most common cover 99% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 3% of visits reach the far half; median 2 words changed). The accelerated run (rleaccel_rec, setting 2b) reached about 10^8 steps; between its phase starts there are 13 kinds of change in 994 phases, a candidate phase map, and 4 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 20450 visits (from step 571645). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 59 in 19998 consecutive same-side pairs; top 5 cover 99%, top 10 99%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.1%.

Words: `a = 01`

Last tape (from the left): `a^26 0 a^174 0 a^394 0 a^242 0 a^10 0 a^266 0 a^320 0 a^3123 0 a^264 0 a^10121 0 a^3717 0 a^5547 0 a^16637 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9979 | R C→C | N3 a, N1 a |  | x0 at N3 → x0 − 1; x1 at N1 → x1 + 3 | 30, 66, 102, … |
| 2 | 4981 | R C→C | N5 a, N1 a |  | x0 at N5 → x0 − 1; x1 at N1 → x1 + 3 | 762, 822, 834, … |
| 3 | 2479 | R C→C | N7 a, N1 a |  | x0 at N7 → x0 − 1; x1 at N1 → x1 + 3 | 2802, 2910, 3018, … |
| 4 | 2156 | R C→C | M a, N1 a |  | x0 at M → x0 − 1; x1 at N1 → x1 + 3 | 9930, 10134, 10338, … |
| 5 | 120 | R C→C | F7 a, N1 a |  | x0 at F7 → x0 − 1; x1 at N1 → x1 + 3 | 5178, 5334, 5382, … |
| 6 | 65 | R C→C | F5 a, N1 a |  | x0 at F5 → x0 − 1; x1 at N1 → x1 + 3 | 5526, 5922, 5946, … |
| 7 | 29 | R C→C | F3 a, N1 a |  | x0 at F3 → x0 − 1; x1 at N1 → x1 + 3 | 6174, 7734, 8514, … |
| 8 | 18 | R A→C | N0 a | at N0: `∅` → `0 a^* 1` | x0 at N0 → x0 − 2; z0 → 2 | 10 |
| 9 | 18 | R C→C | N5 a, N3 a, N1 a | at N4: `1` → `0` | x0 at N5 → x0 − 2; x1 at N3 → x1 + 1; x2 at N1 → x2 + 3 | 730, 802, 1882, … |
| 10 | 14 | R C→C | N7 a, N5 a, N1 a | at N6: `1` → `0` | x0 at N7 → x0 − 2; x1 at N5 → x1 + 1; x2 at N1 → x2 + 3 | 2746, 3430, 3778, … |

**Phase level, side R.** 4958 phase starts (a change of a kind not seen in the last four), 40 kinds of change between consecutive starts, top 10 cover 99%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2474 | R C→C | N7 a, N5 a, N3 a, N1 a |  | x0 at N7 → ? (Δ -2..-1); x1 at N5 → ? (Δ -5..-1); x2 at N3 → ? (Δ -2..8314); x3 at N1 → ? (Δ -8280..12) | 4692, 5208, 5520, … |
| 2 | 2156 | R C→C | M a, N5 a, N3 a, N1 a |  | x0 at M → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 12900, 13920, 14940, … |
| 3 | 120 | R C→C | F7 a, N5 a, N3 a, N1 a |  | x0 at F7 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 8364, 8616, 8664, … |
| 4 | 65 | R C→C | F5 a, N5 a, N3 a, N1 a |  | x0 at F5 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 10944, 11232, 11724, … |
| 5 | 29 | R C→C | F3 a, N5 a, N3 a, N1 a |  | x0 at F3 → x0 − 1; x1 at N5 → x1 − 1; x2 at N3 → x2 − 2; x3 at N1 → x3 + 12 | 9960, 14004, 14328, … |
| 6 | 13 | R C→C | M a, M a, N5 a, N3 a, N1 a | at M: `1` → `0` | x0 at M → x0 − 2; x1 at M → x1 + 1; x2 at N5 → x2 − 1; x3 at N3 → x3 − 2; x4 at N1 → x4 + 12 | 27172, 40108, 44956, … |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `2b` (block size and back symbol chosen by its probe), 252575 macro steps, about 10^8 machine steps, ended by budget. Each token is a run of one 2-cell block. 4000 end visits (10^8 to 10^8 steps); 20 kinds of change, top 10 cover 100%.

Blocks: `a = 01`, `b = 10`, `c = 11`, `d = 00`

Last tape: `a^1 d^1 b^27 a^176 d^1 b^398 a^251 d^1 b^26 a^300 d^1 b^386 a^3255 d^1 b^529 a^10651 d^1 b^4778 a^7668 d^1 b^3911`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1998 | R A→A | N2 a, N0 b |  | x0 at N2 → x0 − 1; x1 at N0 → x1 + 3 | 30, 66, 102, … |
| 2 | 998 | R A→A | N3 b, N0 b |  | x0 at N3 → x0 − 1; x1 at N0 → x1 + 3 | 9534, 9594, 9654, … |
| 3 | 500 | R A→A | N5 a, N0 b |  | x0 at N5 → x0 − 1; x1 at N0 → x1 + 3 | 44238, 44346, 44454, … |
| 4 | 249 | R A→A | N6 b, N0 b |  | x0 at N6 → x0 − 1; x1 at N0 → x1 + 3 | 111198, 111402, 111606, … |
| 5 | 156 | R A→A | M a, N0 b |  | x0 at M → x0 − 1; x1 at N0 → x1 + 3 | 116166, 116562, 116958, … |
| 6 | 75 | R A→A | M b, N0 b |  | x0 at M → x0 − 1; x1 at N0 → x1 + 3 | 136254, 137034, 137814, … |
| 7 | 6 | R A→A | F6 a, N0 b |  | x0 at F6 → x0 − 1; x1 at N0 → x1 + 3 | 150810, 156966, 163122, … |
| 8 | 3 | R A→A | F5 b, N0 b |  | x0 at F5 → x0 − 1; x1 at N0 → x1 + 3 | 155430, 167730, 182166 |

**Phase level, side R.** 995 phase starts, 13 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 497 | R A→A | N5 a, N3 b, N2 a, N0 b |  | x0 at N5 → ? (Δ -2..-1); x1 at N3 → ? (Δ -5..-1); x2 at N2 → ? (Δ -2..8314); x3 at N0 → ? (Δ -8280..12) | 57192, 57708, 58224, … |
| 2 | 248 | R A→A | N6 b, N3 b, N2 a, N0 b |  | x0 at N6 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 124860, 125880, 126900, … |
| 3 | 156 | R A→A | M a, N3 b, N2 a, N0 b |  | x0 at M → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 130032, 132060, 134088, … |
| 4 | 75 | R A→A | M b, N3 b, N2 a, N0 b |  | x0 at M → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 149304, 153348, 157392, … |
| 5 | 6 | R A→A | F6 a, N3 b, N2 a, N0 b |  | x0 at F6 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 204660, 236928, 245076, … |
| 6 | 3 | R A→A | F5 b, N3 b, N2 a, N0 b |  | x0 at F5 → x0 − 1; x1 at N3 → x1 − 1; x2 at N2 → x2 − 2; x3 at N0 → x3 + 12 | 222336, 262728, 286860 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---` and `python3 tools/ruledraft/deepview.py 1RB1RC_1LC1LE_1RD0RA_1LB0RA_0LD1LF_1LD---`.

Visit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 heartbeats): `visit_R_1`, `visit_R_10`, `visit_R_11`, `visit_R_2`, `visit_R_3`, `visit_R_4`, `visit_R_5`, `visit_R_6`, `visit_R_7`, `visit_R_8`, `visit_R_9`.
