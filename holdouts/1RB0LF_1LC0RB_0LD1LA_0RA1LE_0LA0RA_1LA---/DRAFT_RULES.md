# Draft rule table: `1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A Collatz-like map with residues mod 4: each round counts a run (10)^N down two cells per sweep, then rebuilds it into a new N of about 1.5 to 2.75 times the size; four branches of the round map are proved in Lean, carrying the run from blank tape to step 1,842,640,229. Deepest run so far: no halt in 3.05·10^90,539 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 31 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (67% of visits change a word in the far half; median 3 words changed, 90th percentile 3): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^263 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 10250 of 10250 visits (from step 1). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 31 in 10248 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 10`, `b = 101`

Last tape (from the left): `a^7654 1 a^7698 0 b^2551 0 a^6398 1 a^11 0101`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 10175 | L A→A | N0 a, N2 a, N4 b |  | x0 at N0 → x0 + 3; x1 at N2 → x1 − 2; x2 at N4 → x2 + 1 | 165, 191, 217, … |
| 2 | 10 | L A→A | N0 a, N4 b | at N1: `1 a^* 0` → `1100` | x0 at N0 → x0 + 3; x1 at N4 → x1 + 1 | 243, 369, 1237, … |
| 3 | 10 | L A→E | N2 b | at N0: `a^* 1100` → `1 b^* 0 a^* 11` | x0 at N2 → x0 + 1; z0 → 2; z1 → y0 − 2 | 169, 241, 737, … |
| 4 | 10 | L A→A | N0 a, N2 a, N4 a | at N4: `∅` → `b^* 0` | x0 at N0 → x0 + 3; x1 at N2 → x1 − 2; x2 at N4 → x2 − 2; z0 → 2 | 213, 285, 781, … |
| 5 | 6 | L E→A | none | at N0: `1 b^* 0 a^* 11 b^*` → `a^* 1 a^* 0 a^* 1` | z0 → 4; z1 → y1 + 1; z2 → 12 | 294, 862, 1894, … |
| 6 | 5 | L A→A | N0 a | at N2: `a^* 0` → `∅` | x0 at N0 → x0 + 5 | 571, 1873, 6871, … |
| 7 | 4 | L E→A | none | at N0: `1 b^* 0 a^* 11 b^* 0 a^* 1` → `a^* 1 a^* 0 a^* 1 a^* 0101` | z0 → 4; z1 → y1 + 1; z2 → 1/2·y1 + 3/2; z3 → 11 | 484, 4384, 17956, … |
| 8 | 3 | L A→A | N0 a | at N2: `b^* 0 a^* 1 a^* 0101` → `a^* 0 b^*` | x0 at N0 → 11/6·x0 − 2; z0 → 9; z1 → 2 | 1061, 11711, 48773 |
| 9 | 2 | L A→A | N0 a | at N2: `b^* 0 a^* 1` → `a^* 0101` | x0 at N0 → ? (Δ 66..2838); z0 → 11 | 2661, 107997 |
| 10 | 2 | L A→A | N0 a, N2 a | at N3: `0101` → `0 b^*` | x0 at N0 → x0 + 3; x1 at N2 → x1 − 2; z0 → 2 | 2939, 119363 |

**Phase level, side L.** 16 phase starts (a change of a kind not seen in the last four), 5 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5 | L A→A | N0 a, N2 a, N4 b | at N4: `∅` → `0 a^* 1` | x0 at N0 → 10; x1 at N2 → x0 + 7; x2 at N4 → x2 + 1; z0 → 10 | 7979, 19331, 80579, … |
| 2 | 4 | L A→A | N2 a, N6 a | at N7: `∅` → `a^* 0101` | x0 at N2 → 3/2·x0 + 7/2; x1 at N6 → 3/4·x0 + 11/4; z0 → 11 | 2906, 350206, 6080026, … |
| 3 | 3 | L A→A | N0 a, N2 a, N4 b | at N5: `0 a^* 1 a^* 0101` → `∅` | x0 at N0 → 11/4·x1 + 20; x1 at N2 → 9; x2 at N4 → x2 − 1 | 5601, 780351, 13649217 |
| 4 | 2 | L A→A | N0 a, N2 a, N4 b | at N5: `0 a^* 1` → `∅` | x0 at N0 → ? (Δ 194..8510); x1 at N2 → 9; x2 at N4 → x2 − 1 | 61073, 104018465 |
| 5 | 1 | L A→A | N0 a, N2 a | at N4: `∅` → `0 a^* 1` | x0 at N0 → x0 + 3; x1 at N2 → x1 + 4; z0 → 10 | 1566 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 119107 macro steps, about 10^263 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^125 to 10^263 steps); 698 kinds of change, top 10 cover 28%.

Blocks: `a = 101010`, `b = 101011`, `c = 010101`, `d = 010100`, `e = 101101`, `f = 010010`, `g = 110100`, `h = 100101`, `i = 111010`, `j = 100110`, `k = 101001`, `l = 010110`, `m = 001011`, `n = 011011`, `o = 110101`, `p = 001010`, `q = 010111`, `r = 011101`, `s = 110110`, `t = 110010`, `u = 111011`, `v = 001001`, `w = 010000`, `x = 011010`, `y = 101100`, `z = 101110`

Last tape: `a^5 b^1 c^127097121601075807922372971102615179504846616816871425112269940687585543052639437556553218819903054347385841932151459108715186418365 q^1 c^97441126560824786073819277845338304287049072892934759252740287860482249673690235460024134428592341666329145481316118650014976254083 x^1 a^48014468160406416326229789083210178924053166353040316153524199815310094042108231965808993776407820531234651396590551218847959313599 i^1 a^8473141440071720528158198073507678633656441121124761674151329379172369536842629170436881254660203623159056128810097273914345761225 b^1 m^1 n^2 w^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 131 | L A→A | none | at N0: `c^* a^* k^*` → `i^* a^* o^* c^* m^*` | z0 → 1; z1 → y0; z2 → 1; z3 → y1 − 1; z4 → 1 | ~1e63, ~1e63, ~1e63, … |
| 2 | 128 | L E→A | none | at N0: `a^* b^* c^* d^*` → `c^* a^* h^*` | z0 → y0 + 2; z1 → y2; z2 → 1 | ~1e63, ~1e63, ~1e63, … |
| 3 | 128 | L A→E | none | at N0: `h^* c^* l^* a^* k^*` → `a^* b^* c^* m^*` | z0 → y1 + 2; z1 → 1; z2 → y3; z3 → 1 | ~1e63, ~1e63, ~1e64, … |
| 4 | 122 | L E→A | none | at N0: `a^* b^* c^* f^*` → `c^* a^* l^*` | z0 → y0 + 2; z1 → y2; z2 → 1 | ~1e64, ~1e64, ~1e64, … |
| 5 | 120 | L F→A | none | at N0: `p^* a^* e^* c^* f^*` → `h^* c^* l^* a^* l^*` | z0 → 1; z1 → y1 + 1; z2 → 1; z3 → y3; z4 → 1 | ~1e64, ~1e64, ~1e64, … |
| 6 | 103 | L E→A | N4 n | at N0: `a^* b^* c^* m^*` → `c^* a^* k^*` | x0 at N4 → ? (Δ 1..~1e128); z0 → ? (6..~1e129); z1 → ? (1..~1e128); z2 → 1 | ~1e63, ~1e64, ~1e64, … |
| 7 | 100 | L A→E | N5 e | at N0: `h^* c^* l^* a^* h^*` → `a^* b^* c^* d^*` | x0 at N5 → ? (Δ 1..~1e125); z0 → ? (3..~1e130); z1 → 1; z2 → ? (1..~1e124); z3 → 1 | ~1e63, ~1e64, ~1e64, … |
| 8 | 95 | L A→F | N3 c, N5 n | at N0: `i^* a^* o^*` → `p^* a^* e^*` | x0 at N3 → ? (Δ −~1e119..-1); x1 at N5 → ? (Δ 1..~1e119); z0 → 1; z1 → ? (4..~1e129); z2 → 1 | ~1e63, ~1e63, ~1e63, … |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---` and `python3 tools/ruledraft/deepview.py 1RB0LF_1LC0RB_0LD1LA_0RA1LE_0LA0RA_1LA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 5 rules, each for every value of its variables and any tape beyond its window; together they apply to 10200 of the 10248 observed consecutive visits.

- `visit_L_1` (6762 visits): `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 0^inf` → `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 0^inf`
- `visit_L_2` (3404 visits): `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf` → `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0 (10)^v6+2 1 (10)^v8+2 0 1 0 1 0^inf`
- `visit_L_3` (24 visits): `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (101)^v4+2 0^inf` → `0^inf A> (10)^v0+5 1 (10)^v2 0 (101)^v4+3 0^inf`
- `visit_L_4` (6 visits): `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 0^inf` → `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 0^inf`
- `visit_L_5` (4 visits): `0^inf A> (10)^v0+2 1 (10)^v2+2 0 (10)^v4+2 1 R` → `0^inf A> (10)^v0+5 1 (10)^v2 0 1 0 1 1 0 1 0 (10)^v4 1 R`
