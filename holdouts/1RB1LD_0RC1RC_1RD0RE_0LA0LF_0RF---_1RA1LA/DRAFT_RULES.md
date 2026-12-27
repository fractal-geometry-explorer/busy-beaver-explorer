# Draft rule table: `1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family F01. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A bouncer on a tape of 110-units: each round, a growth phase turns every four units into six and a stall phase re-reads the tape, so the length grows by about 3/2 per round, while a short zone of defects at the left end is rewritten; the zone's rule is not decoded. Accelerated run: no halt in 1.37e22057 steps.

**Why a rule table is or is not there yet.** At 10^9 steps the 19998 visits to the tape ends show 32 different kinds of change (6 of them first seen in the second half); the 10 most common cover only 100%. A visit often changes the tape far from the end the head came from (32% of visits change a word in the far half; median 3 words changed, 90th percentile 5): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 6b) reached about 10^257 steps; between its phase starts there are 127 kinds of change in 127 phases.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 23675 visits (from step 23959526). **Verdict: scattered** (many kinds of change, none dominant). Kinds: 32 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 110`, `b = 1`

Last tape (from the left): `b^3 0 a^2 b^11 0 a^4096 b^18566 0 b^3 0`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 5666 | R D→D | N6 a, N5 b, N3 b | at N1: `b^* 0` → `∅` | x0 at N6 → x0 − 1; x1 at N5 → x2 + 9; x2 at N3 → 3 | 70, 134, 198, … |
| 2 | 5661 | R D→D | N4 a, N3 b, N1 b | at N0: `∅` → `b^* 0` | x0 at N4 → x0 − 3; x1 at N3 → 5; x2 at N1 → x1 + 3; z0 → 3 | 118, 182, 246, … |
| 3 | 4314 | R A→A | N4 a, N3 b | at N2: `0 b^*` → `∅` | x0 at N4 → x0 − 1; x1 at N3 → y0 + 12 | 109, 205, 301, … |
| 4 | 4311 | R A→A | N2 a, N1 b | at N0: `∅` → `0 b^*` | x0 at N2 → x0 − 3; x1 at N1 → 5; z0 → x1 + 6 | 173, 269, 365, … |
| 5 | 5 | R D→D | N2 a, N1 b | at N0: `∅` → `b^* 0 b^* 0` | x0 at N2 → x0 − 4; x1 at N1 → x1 + 2; z0 → 5; z1 → 3 | 54 |
| 6 | 4 | R A→A | N5 b | at N4: `0 b^* 0 b^*` → `∅` | x0 at N5 → ? (Δ 6066..30852) | 32365, 48685, 72973, … |
| 7 | 4 | R F→A | N1 a | at N0: `00` → `b^* 0 b^* 0010` | x0 at N1 → x0 − 4; z0 → 5; z1 → 8 | 78 |
| 8 | 3 | R A→A | N1 b | at N2: `a^*` → `b^* 0` | x0 at N1 → x0 + 6; z0 → 5 | 32333, 72941, 164525 |
| 9 | 3 | R A→D | N3 b | at N1: `b^* 0010` → `a^* b^* 0` | x0 at N3 → x0 + 3; z0 → 1/3·y0; z1 → 3 | 16217, 36521, 82313 |
| 10 | 3 | R D→D | F5 a, N3 b |  | x0 at F5 → x0 − 1; x1 at N3 → x1 + 3 | 32430, 32446, 32462 |

**Phase level, side R.** 10 phase starts (a change of a kind not seen in the last four), 8 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R A→D | F3 b | at N6: `b^* 0 a^* b^* 0 b^* 0010` → `a^* b^* 0 b^* 0 b^* 0` | x0 at F3 → x0 + 3; z0 → ? (4553..10277); z1 → 5; z2 → 17; z3 → 3 | 55554404, 282264872 |
| 2 | 1 | R D→D | F5 a, F6 b, N5 b, N3 b | at N6: `a^*` → `∅` | x0 at F5 → x0 − 2; x1 at F6 → x1 − 3; x2 at N5 → x2 − 3; x3 at N3 → x3 + 6057 | 16448868 |
| 3 | 1 | R D→A | F0 b | at F2: `a^* b^* 0 a^* b^* 0 b^* 0 b^* 0 b^* 0` → `b^* 0 b^* 0 a^* b^* 0 b^* 0010` | x0 at F0 → x0 + 6; z0 → 12; z1 → 3; z2 → 2021; z3 → 5; z4 → 26 | 179130 |
| 4 | 1 | R A→D | F0 b | at F2: `b^* 0 b^* 0 a^* b^* 0 b^* 0010` → `a^* b^* 0 a^* b^* 0 b^* 0 b^* 0` | x0 at F0 → x0 + 3; z0 → 4; z1 → 3; z2 → 3035; z3 → 5; z4 → 17; z5 → 3 | 24746644 |
| 5 | 1 | R D→A | F0 b, F2 a, F3 b | at N6: `a^* b^* 0 b^* 0 b^* 0` → `b^* 0 a^* b^* 0 b^* 0010` | x0 at F0 → x0 − 9; x1 at F2 → x1 + 5; x2 at F3 → x2 + 2; z0 → 3; z1 → 3032; z2 → 5; z3 → 26 | 37085442 |
| 6 | 1 | R D→A | F2 a, F3 b | at N6: `a^* b^* 0 b^* 0 b^* 0` → `b^* 0010` | x0 at F2 → x0 + 4557; x1 at F3 → x1 − 3; z0 → 26 | 83718130 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 73218 macro steps, about 10^257 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^103 to 10^257 steps); 779 kinds of change, top 10 cover 26%.

Blocks: `a = 001110`, `b = 111011`, `c = 011101`, `d = 101101`, `e = 111111`, `f = 111101`, `g = 110110`, `h = 110111`, `i = 011011`, `j = 011001`, `k = 001101`, `l = 011111`, `m = 111001`, `n = 101110`, `o = 111110`, `p = 100110`, `q = 101111`, `r = 111100`, `s = 101100`, `t = 110101`, `u = 000001`, `v = 110011`, `w = 000011`, `x = 010110`, `y = 100000`, `z = 011010`

Last tape: `w26^1 i^2 j^1 d^107592662362803765205084885689985794413953368411167928319405312558872404929265462095833819658329768434867512808667514512208663992 s^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 113 | R D→A | N2 i | at N1: `e^* k^*` → `l^* e^* m^*` | x0 at N2 → x0 − 2; z0 → 2; z1 → y0; z2 → 1 | 170, 266, ~1e126 |
| 2 | 113 | R C→F | N3 d | at N2: `f^* e^* p^*` → `q^* e^* r^*` | x0 at N3 → ? (Δ −~1e123..-1); z0 → 1; z1 → ? (2..~1e124); z2 → 1 | 106, 202, ~1e105, … |
| 3 | 109 | R A→D | none | at N2: `l^* e^* m^*` → `e^* k^*` | z0 → y1 + 3; z1 → 1 | 208, ~1e53, ~1e53, … |
| 4 | 105 | R F→C | none | at N2: `q^* e^* r^*` → `e^* p^*` | z0 → y1 + 3; z1 → 1 | 208, ~1e52, ~1e54, … |
| 5 | 102 | R C→C | N3 i, N1 e | at N2: `l^*` → `b^*` | x0 at N3 → x0 − 1; x1 at N1 → x1 + 1; z0 → 1 | 118, 182 |
| 6 | 100 | R D→A | N3 i | at N2: `b^* e^* k^*` → `l^* e^* m^*` | x0 at N3 → ? (Δ −~1e121..-1); z0 → 1; z1 → ? (2..~1e121); z2 → 1 | 106, 202, ~1e107, … |
| 7 | 98 | R C→F | N2 d | at N1: `e^* p^*` → `q^* e^* r^*` | x0 at N2 → x0 − 2; z0 → 2; z1 → y0; z2 → 1 | 170, 266, ~1e63, … |
| 8 | 98 | R D→D | N2 g | at N1: `∅` → `h^*` | x0 at N2 → x0 − 2; z0 → 2 | 118, 182 |

**Phase level, side R.** 128 phase starts, 127 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R C→A | none | at F0: `u^* h^* i^* d^* f^* g^* h^* i^* l^* e^* b^*` → `w^* d^* h^* e^* h^* i^* b^* e^* m^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → 1; z5 → 8; z6 → 1; z7 → ~1e51; z8 → 1 | ~1e104 |
| 2 | 1 | R A→C | none | at F0: `w^* d^* h^* e^* h^* i^* b^* e^* m^*` → `c^* n^* o^* b^* i^* l^* e^* b^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1; z4 → ~1e51; z5 → 1; z6 → 3; z7 → 1 | ~1e104 |
| 3 | 1 | R C→C | N3 i | at N5: `o^* b^*` → `h^*` | x0 at N3 → x0 + ~1e52; z0 → 2 | ~1e106 |
| 4 | 1 | R C→D | none | at N6: `c^* n^* h^* i^* l^* e^* b^*` → `w^* d^* g^* b^* l^* e^* i^* b^* e^* k^*` | z0 → 1; z1 → 1; z2 → 2; z3 → 1; z4 → 1; z5 → 1; z6 → ~1e52; z7 → 1; z8 → 4; z9 → 1 | ~1e106 |
| 5 | 1 | R D→C | none | at F0: `w^* d^* g^* b^* l^* e^* i^* b^* e^* k^*` → `a^* b^* d^* q^* d^* f^* e^* p^*` | z0 → 1; z1 → 2; z2 → 1; z3 → 1; z4 → ~1e52; z5 → 1; z6 → 4; z7 → 1 | ~1e106 |
| 6 | 1 | R C→D | none | at N7: `a^* b^* d^* q^* d^* f^* e^* p^*` → `w^* d^* g^* h^* i^* b^* e^* k^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 2; z4 → ~1e53; z5 → 1; z6 → 4; z7 → 1 | ~1e107 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA` and `python3 tools/ruledraft/deepview.py 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA`.

## Visit rules proved in Lean

The generated rules did not compile; none are claimed.
