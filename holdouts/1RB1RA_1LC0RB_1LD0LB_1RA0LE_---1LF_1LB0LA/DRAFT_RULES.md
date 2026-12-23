# Draft rule table: `1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Phases in which a zero block z becomes about 3z/2 (z = 4k+1 gives 6k+1, z = 4k+3 gives 6k+7), while a stack of blocks on its left records z mod 4; Lean proves that a phase depends on z only through z mod 4, and checks 900 phases (10^319 steps, kernel) and 5000 phases (10^1763 steps) with no halt; open. Deepest run so far: no halt in 2.16·10^163,946 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 23 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 2 words changed). The number of words on the tape keeps growing (1 → 13 over the window), so a rule table needs list-level rules, not a fixed set of registers. The accelerated run (rleaccel_rec, setting 6b) reached about 10^1221 steps; between its phase starts there are 120 kinds of change in 253 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 19996 of 19996 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 23 in 19994 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 0`, `b = 1`

Last tape (from the left): `b^6 a^24 b^6 a^24 b^12 a^18 b^6 a^4 b^6 a^12 b^6 a^17263 b^22658`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 19874 | R A→A | N1 a, N0 b |  | x0 at N1 → x0 − 4; x1 at N0 → x1 + 6 | 108, 138, 168, … |
| 2 | 20 | R B→B | N1 a | at N0: `∅` → `b^* a^*` | x0 at N1 → x0 − 5; z0 → 6; z1 → 2 | 25 |
| 3 | 20 | R B→A | N2 b | at N1: `a^* 1` → `0 b^*` | x0 at N2 → x0 − 1; z0 → 6 | 25 |
| 4 | 20 | R A→A | N2 b | at N1: `a^* b^*` → `∅` | x0 at N2 → x0 + 14 | 48 |
| 5 | 19 | R A→A | N3 a, N2 b, N0 b | at N1: `0` → `a^*` | x0 at N3 → x0 − 4; x1 at N2 → x1 + 1; x2 at N0 → x2 + 2; z0 → 4 | 58 |
| 6 | 10 | R A→A | N0 b | at N1: `a^*` → `0` | x0 at N0 → x0 + 6 | 38, 138, 228, … |
| 7 | 5 | R A→B | N3 a, N2 b | at N1: `0 b^*` → `a^* 1` | x0 at N3 → x0 − 4; x1 at N2 → x1 + 8; z0 → y0 − 2 | 2002, 4242, 21412, … |
| 8 | 4 | R A→B | N2 b | at N1: `0 b^*` → `a^* 1` | x0 at N2 → x0 + 8; z0 → y0 − 2 | 92, 172, 272, … |
| 9 | 4 | R A→B | N3 a, N2 b, N1 a, N0 b | at N0: `∅` → `a^* 1` | x0 at N3 → x0 − 4; x1 at N2 → 6; x2 at N1 → ? (Δ 9..29); x3 at N0 → 6; z0 → x3 − 2 | 2978, 6388, 71998, … |
| 10 | 3 | L F→F | N2 b, N4 b |  | x0 at N2 → x0 + 8; x1 at N4 → 3/2·x1 + 5/2 | 312, 654, 1372 |

**Phase level, side R.** 18 phase starts (a change of a kind not seen in the last four), 8 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | R A→A | N3 a, N2 b, N1 a |  | x0 at N3 → x0 − 4; x1 at N2 → x1 + 8; x2 at N1 → 3/2·x2 + 19/2 | 59860, 298674, 7585054, … |
| 2 | 4 | R A→A | N3 a, N2 b, N1 a, N0 b | at N0: `∅` → `a^* b^*` | x0 at N3 → x0 − 4; x1 at N2 → 6; x2 at N1 → ? (Δ -21551..-327); x3 at N0 → x3 − 20; z0 → 3/2·x2 + 13/2; z1 → 26 | 133004, 668530, 86263336, … |
| 3 | 2 | R A→A | N3 a, N1 a, N0 b | at N0: `∅` → `a^* b^*` | x0 at N3 → x0 − 4; x1 at N1 → 4; x2 at N0 → x2 − 20; z0 → ? (95..1877); z1 → 26 | 5514, 1498830 |
| 4 | 2 | R A→A | N4 b, N3 a, N2 b | at N1: `a^* b^*` → `∅` | x0 at N4 → x0 + 14; x1 at N3 → ? (Δ 229..2821); x2 at N2 → x2 + 20 | 26622, 3371598 |
| 5 | 1 | R A→A | N2 b, N1 a |  | x0 at N2 → x0 + 8; x1 at N1 → x1 + 18 | 1398 |
| 6 | 1 | R A→A | N2 b, N1 a, N0 b | at N0: `∅` → `a^* b^*` | x0 at N2 → x0 − 32; x1 at N1 → x1 + 1; x2 at N0 → x2 − 20; z0 → 59; z1 → 26 | 2776 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 116824 macro steps, about 10^1221 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^704 to 10^1221 steps); 110 kinds of change, top 10 cover 64%.

Blocks: `a = 000001`, `b = 111110`, `c = 000000`, `d = 111111`, `e = 000111`, `f = 111000`, `g = 011111`, `h = 100000`, `i = 100111`, `j = 100001`, `k = 111001`, `l = 000011`, `m = 100011`, `n = 001111`, `o = 110111`, `p = 111011`, `q = 111100`, `r = 110000`, `s = 101111`

Last tape: `a^1 b^1 c^3 a^1 b^1 c^3 a^1 d^1 b^1 c^2 a^1 b^1 e^1 d^1 f^1 c^2 e^1 f^1 g^1 h^1 a^1 d^1 b^1 c^5 a^1 b^1 e^1 f^1 c^3 e^1 d^1 f^1 c^7 g^1 h^1 g^1 h^1 c^8 a^1 b^1 ...`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 527 | R A→A | N2 c | at N1: `n^* o^*` → `l^* d^*` | x0 at N2 → x0 − 1; z0 → 1; z1 → 3 | 126 |
| 2 | 480 | R B→A | N1 c | at N0: `n^*` → `d^* l^* d^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 102 |
| 3 | 287 | R A→A | N0 d | at N3: `h^* c^* l^*` → `m^*` | x0 at N0 → ? (Δ ~1e351..~1e610); z0 → 1 | ~1e704, ~1e704, ~1e705, … |
| 4 | 257 | R A→A | N0 d | at N2: `c^*` → `∅` | x0 at N0 → x0 + 3/2·y0 | ~1e374, ~1e480, ~1e604, … |
| 5 | 237 | R B→A | none | at N0: `c^*` → `l^* d^*` | z0 → 1; z1 → 3/2·y0 − 1/2 | ~1e705, ~1e707, ~1e708, … |
| 6 | 225 | R A→A | N0 d | at N4: `f^* c^* d^* l^*` → `p^*` | x0 at N0 → 3/2·y1 + 7/2; z0 → 1 | ~1e706, ~1e707, ~1e709, … |
| 7 | 222 | R A→A | N0 d | at N3: `c^* d^*` → `∅` | x0 at N0 → 3/2·y0 + 2 | ~1e707, ~1e709, ~1e711, … |
| 8 | 205 | R B→A | N0 c | at N0: `∅` → `l^* d^*` | x0 at N0 → ? (Δ −~1e608..-3); z0 → 1; z1 → ? (4..~1e609) | 264, ~1e710, ~1e711, … |

**Phase level, side R.** 254 phase starts, 120 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 26 | R B→B | N4 c, N1 c | at N3: `∅` → `a^* b^*` | x0 at N4 → x0 − 1; x1 at N1 → 3/2·x1 + 1/2; z0 → 1; z1 → 1 | ~1e714, ~1e719, ~1e801, … |
| 2 | 25 | R A→A | N5 c, N2 c | at N4: `∅` → `e^* f^*` | x0 at N5 → x0 − 1; x1 at N2 → 3/2·x1 + 1; z0 → 1; z1 → 1 | ~1e728, ~1e769, ~1e782, … |
| 3 | 20 | R A→A | N2 c | at N5: `∅` → `d^*` | x0 at N2 → 3/2·x0 + 1; z0 → 1 | ~1e729, ~1e733, ~1e770, … |
| 4 | 12 | R A→A | N2 c | at N5: `c^*` → `e^* f^*` | x0 at N2 → 3/2·x0 + 1; z0 → 1; z1 → 1 | ~1e733, ~1e736, ~1e796, … |
| 5 | 10 | R B→B | N1 c | at N4: `∅` → `d^*` | x0 at N1 → 3/2·x0 + 1/2; z0 → 1 | ~1e720, ~1e840, ~1e877, … |
| 6 | 10 | R A→A | N6 d, N2 c |  | x0 at N6 → x0 + 1; x1 at N2 → 3/2·x1 + 1 | ~1e770, ~1e783, ~1e884, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA` and `python3 tools/ruledraft/deepview.py 1RB1RA_1LC0RB_1LD0LB_1RA0LE_---1LF_1LB0LA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 19297 of the 19994 observed consecutive visits.

- `visit_R_1` (9454 visits): `0^inf (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
- `visit_R_2` (6070 visits): `0^inf (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
- `visit_R_3` (3773 visits): `0^inf (11)^v12 1 1 1 1 (00)^v11 0 0 0 0 (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 0 0 0 0 (11)^v0 1 1 1 A> 1 0^inf` → `0^inf (11)^v12 1 1 1 1 (00)^v11 0 0 0 0 (11)^v10 1 1 1 1 (00)^v9 0 0 0 0 (11)^v8 1 1 1 1 (00)^v7 0 0 0 0 (11)^v6 1 1 1 1 (00)^v5 0 0 0 0 (11)^v4 1 1 1 1 (00)^v3 0 0 0 0 (11)^v2 1 1 1 1 (00)^v1 0 (11)^v0 1 1 1 1 1 1 1 1 1 A> 1 0^inf`
