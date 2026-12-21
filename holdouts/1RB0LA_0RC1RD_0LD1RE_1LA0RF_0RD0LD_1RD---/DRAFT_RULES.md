# Draft rule table: `1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** The run is two small sweep transducers on the gap list (12 states, proved in Lean); it halts iff a right sweep meets a 0-gap in state F, which first needs a bounce, and none occurs to 9e11 steps. Open.

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 47 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (75% of visits change a word in the far half; median 3 words changed, 90th percentile 3): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^219 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 9891 of 9891 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 47 in 9889 consecutive same-side pairs; top 5 cover 99%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 01`, `b = 101`

Last tape (from the left): `1010 a^1148 1 a^2293 b^2307 0 a^10862 1 a^6925`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9047 | R D→D | N4 b, N2 a, N0 a |  | x0 at N4 → x0 + 1; x1 at N2 → x1 − 2; x2 at N0 → x2 + 3 | 223, 249, 275, … |
| 2 | 761 | R D→D | F0 b, N6 a, N4 a, N2 a, N0 a |  | x0 at F0 → x0 + 1; x1 at N6 → x1 − 2; x2 at N4 → x2 + 1; x3 at N2 → x3 − 1; x4 at N0 → x4 + 3 | 81141, 81173, 81205, … |
| 3 | 10 | R D→D | N2 a, N0 a | at N3: `1010` → `b^* 0` | x0 at N2 → x0 − 2; x1 at N0 → x1 + 3; z0 → 2 | 167, 197, 295, … |
| 4 | 8 | R D→D | N4 b, N0 a | at N3: `0 a^* 1` → `∅` | x0 at N4 → x0 + 1; x1 at N0 → x1 + 4 | 193, 529, 1229, … |
| 5 | 5 | R D→E | N2 b | at N1: `0011 a^*` → `11 a^* 1011` | x0 at N2 → x0 + 1; z0 → y0 | 73, 217, 1105, … |
| 6 | 4 | R D→D | N2 a, N0 a | at N3: `0` → `1010` | x0 at N2 → x0 − 2; x1 at N0 → x1 + 3 | 141, 1149, 123901, … |
| 7 | 4 | R D→D | N4 b, N0 a | at N3: `0 a^* 1` → `0011` | x0 at N4 → x0 + 1; x1 at N0 → x1 + 3 | 327, 1881, 64209, … |
| 8 | 3 | R E→D | none | at N2: `0 a^* 1011` → `1010 a^* 1 a^*` | z0 → y0 − 2; z1 → 4 | 172, 764, 24508 |
| 9 | 3 | R D→D | N0 a | at N1: `b^*` → `1` | x0 at N0 → ? (Δ 9..681) | 5543, 11423, 25787 |
| 10 | 3 | R D→E | none | at N1: `1 a^*` → `1010 a^* 1011` | z0 → y0 | 3221, 7253, 16325 |

**Phase level, side R.** 13 phase starts (a change of a kind not seen in the last four), 11 kinds of change between consecutive starts, top 10 cover 92%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R D→D | N2 a |  | x0 at N2 → ? (Δ 504..1134) | 1182732, 5976024 |
| 2 | 1 | R D→D | F0 b, N5 a, N2 a, N0 a | at F1: `0 a^* 1` → `11` | x0 at F0 → x0 + 2; x1 at N5 → x1 + 12; x2 at N2 → x2 + 7; x3 at N0 → x3 + 3 | 2930 |
| 3 | 1 | R D→D | N5 a, N2 a, N0 a | at N7: `b^* 11` → `1010` | x0 at N5 → x0 − 14; x1 at N2 → x1 − 2; x2 at N0 → x2 + 53 | 7596 |
| 4 | 1 | R D→D | N5 a, N2 a, N0 a | at N6: `1010` → `b^* 0 a^* 1` | x0 at N5 → x0 + 8; x1 at N2 → x1 + 69; x2 at N0 → x2 − 56; z0 → 2; z1 → 4 | 11356 |
| 5 | 1 | R D→D | F0 b, N7 a, N5 a, N2 a, N0 a |  | x0 at F0 → x0 + 1; x1 at N7 → x1 − 2; x2 at N5 → x2 + 69; x3 at N2 → x3 + 43; x4 at N0 → x4 + 3 | 62459 |
| 6 | 1 | R D→D | N7 a, N5 a | at N4: `b^* 0 a^* 1 a^*` → `∅` | x0 at N7 → x0 + 392; x1 at N5 → x1 − 76 | 148387 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 126662 macro steps, about 10^219 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^114 to 10^219 steps); 969 kinds of change, top 10 cover 28%.

Blocks: `a = 010110`, `b = 110110`, `c = 100101`, `d = 010101`, `e = 011010`, `f = 101010`, `g = 111010`, `h = 101101`, `i = 010100`, `j = 110100`, `k = 110101`, `l = 011101`, `m = 101001`, `n = 101110`, `o = 101011`, `p = 010111`, `q = 100100`, `r = 100010`, `s = 010010`, `t = 000001`, `u = 000101`, `v = 001010`, `w = 011011`, `x = 001011`, `y = 010011`, `z = 101000`

Last tape: `t^1 w^121378549312335711541784228171379567264978670140608729803290374536907125612554019114410460162590071707698 f^15887103454436829799580202309542792248682763713959675967586229022719621552398737168530613563503456052407289 h^1 m^1 d^602851009450896267869734645203552245873257429013292129159460363337976810928657619727235646948508557192378783 e^1 f^4429137940647780494018655826722467919749673415986846161928091745448324570595350824248400276574327765204906046 n^1 f^3082862258643086032999983004540317415055489025831489095220084871619824091729734358317596463533942583495794185 h^1 d^219088885591823879522`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 130 | R D→D | none | at N2: `c^* d^* f^*` → `j^* f^* o^* d^* p^*` | z0 → 1; z1 → y1 − 1; z2 → 1; z3 → y2; z4 → 1 | ~1e57, ~1e57, ~1e58, … |
| 2 | 128 | R D→E | none | at N4: `c^* d^* e^* f^* m^*` → `j^* f^* k^* d^*` | z0 → 1; z1 → y1; z2 → 1; z3 → y3 + 2 | ~1e57, ~1e58, ~1e60, … |
| 3 | 118 | R F→D | none | at N4: `s^* f^* h^* d^* i^*` → `e^* d^* e^* f^* m^*` | z0 → 1; z1 → y1; z2 → 1; z3 → y3 + 1; z4 → 1 | ~1e57, ~1e59, ~1e61, … |
| 4 | 113 | R E→D | N4 b | at N3: `j^* f^* k^* d^*` → `c^* d^* f^*` | x0 at N4 → ? (Δ 1..~1e106); z0 → 1; z1 → ? (1..~1e107); z2 → ? (6..~1e108) | ~1e57, ~1e60, ~1e60, … |
| 5 | 112 | R D→F | N5 b, N3 f | at N2: `o^* d^* p^*` → `h^* d^* i^*` | x0 at N5 → ? (Δ 1..~1e76); x1 at N3 → ? (Δ −~1e76..-1); z0 → 1; z1 → ? (4..~1e108); z2 → 1 | ~1e58, ~1e60, ~1e60, … |
| 6 | 109 | R E→D | none | at N3: `s^* f^* k^* d^*` → `e^* d^* f^*` | z0 → 1; z1 → y1; z2 → y3 + 2 | ~1e58, ~1e59, ~1e59, … |
| 7 | 106 | R E→D | none | at N3: `v^* f^* k^* d^*` → `m^* d^* f^*` | z0 → 1; z1 → y1; z2 → y3 + 2 | ~1e58, ~1e59, ~1e60, … |
| 8 | 99 | R D→E | N5 h | at N4: `m^* d^* e^* f^* m^*` → `v^* f^* k^* d^*` | x0 at N5 → ? (Δ 1..~1e75); z0 → 1; z1 → ? (1..~1e107); z2 → 1; z3 → ? (3..~1e108) | ~1e58, ~1e60, ~1e60, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---` and `python3 tools/ruledraft/deepview.py 1RB0LA_0RC1RD_0LD1RE_1LA0RF_0RD0LD_1RD---`.

Visit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 heartbeats): `visit_R_1`, `visit_R_2`, `visit_R_3`, `visit_R_4`, `visit_R_5`, `visit_R_6`.
