# Draft rule table: `1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A long run of the word 110 that grows by a factor of about 3/2 from one visit of the left end to the next (a Collatz-like 3n/2 map), with a short left-end word of small counts that changes at each visit. Deepest run so far: no halt in 4.60·10^202,939 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 12 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 0% of visits reach the far half; median 4 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^934 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 29705 visits (from step 112859047). **Verdict: drafted** (a short table covers the run). Kinds: 12 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 110`

Last tape (from the left): `a^6 0 a^3 0 b^7653 a^21788 00`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9996 | R B→F | N3 a | at N2: `0 a^* 01` → `00` | x0 at N3 → x0 + 3 | 10 |
| 2 | 9977 | R F→B | N2 b, N1 a | at N0: `00` → `0 a^* 01` | x0 at N2 → x0 − 2; x1 at N1 → x1 + 6; z0 → 2 | 247, 301, 355, … |
| 3 | 6 | R F→B | N5 a | at N2: `0 a^* 00` → `01` | x0 at N5 → x0 + y0 + 4 | 175, 99715, 149719, … |
| 4 | 5 | R F→B | none | at N2: `b^* a^* 00` → `a^* 0 a^* 0 a^* 01` | z0 → 2; z1 → y1 + 6; z2 → 2 | 121, 99661, 149665 |
| 5 | 3 | R A→A | N1 b | at N0: `01` → `a^* 0 a^* 001` | x0 at N1 → x0 − 3; z0 → 11; z1 → 3 | 91 |
| 6 | 3 | R A→B | N3 a, N1 a | at N0: `001` → `0 a^* 01` | x0 at N3 → x0 + 3; x1 at N1 → x1 + 2; z0 → 2 | 73 |
| 7 | 3 | R F→B | N4 b, N3 a | at N1: `a^* 00` → `b^* a^* 0 a^* 01` | x0 at N4 → x0 − 1; x1 at N3 → x1 − 9; z0 → 3; z1 → 11; z2 → 2 | 117 |
| 8 | 1 | R F→A | N3 a | at N1: `a^* 00` → `b^* 01` | x0 at N3 → x0 + 3; z0 → 5541 | 44351 |
| 9 | 1 | R F→A | N1 a | at N0: `00` → `0 b^* 01` | x0 at N1 → x0 − 24969; z0 → 8324 | 66615 |
| 10 | 1 | R F→B | none | at N2: `b^* a^* 00` → `a^* 0 a^* 01` | z0 → 37472; z1 → 2 | 224833 |

**Phase level, side R.** 4 phase starts (a change of a kind not seen in the last four), 3 kinds of change between consecutive starts, top 10 cover 100%.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R B→B | N6 a | at N4: `b^* a^* 0` → `∅` | x0 at N6 → x0 + 24951 | 207655360 |
| 2 | 1 | R B→B | N3 a | at N5: `a^* 0` → `b^*` | x0 at N3 → x0 − 24918; z0 → 8318 | 217308 |
| 3 | 1 | R B→B | N6 a, N4 b | at N4: `∅` → `a^* 0` | x0 at N6 → x0 + 3; x1 at N4 → x1 + 4167; z0 → 3 | 468308608 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 124469 macro steps, about 10^934 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^669 to 10^934 steps); 326 kinds of change, top 10 cover 34%.

Blocks: `a = 000111`, `b = 111111`, `c = 011011`, `d = 111011`, `e = 011111`, `f = 111001`, `g = 001110`, `h = 110110`, `i = 111100`, `j = 110111`, `k = 011110`, `l = 111110`, `m = 110011`, `n = 011101`, `o = 101101`, `p = 111101`, `q = 101111`, `r = 010000`, `s = 000011`, `t = 001111`, `u = 101110`, `v = 011010`, `w = 010101`, `x = 000001`, `y = 010110`, `z = 100000`

Last tape: `d^1 c^1 e^1 n^1 o^54952247381372422361572207988345789821114245935650942064839977729157689993602739862902021169562888704422169951435432392424135625974659561241124473957310149838698152357660254068900300004120948753119530766038434137695586839975025687115934965668446602302898861069442542132527265243402461264986589880505098131554848273243331000288321687641092719473311099610577834092844884703340995066484451907207923292738000367433366834646013363191334621658681830357851291745359743902772 q^1 b^1 u^1 i^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 141 | R A→F | N1 h | at N0: `i^*` → `j^* b^* j^* k^*` | x0 at N1 → x0 − 2; z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 90 |
| 2 | 141 | R F→C | none | at N1: `j^* k^*` → `l^* b^* m^*` | z0 → 1; z1 → 1; z2 → 1 | 76 |
| 3 | 141 | R C→C | N1 b | at N4: `j^* b^* l^*` → `l^* j^*` | x0 at N1 → x0 + 2; z0 → 1; z1 → 1 | 258 |
| 4 | 139 | R F→C | N1 c | at N0: `k^*` → `b^* d^* o^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 86 |
| 5 | 139 | R C→B | N2 b | at N1: `d^* o^*` → `e^* f^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 80 |
| 6 | 139 | R B→B | N3 c | at N2: `b^* e^*` → `e^* c^* b^*` | x0 at N3 → x0 − 1; z0 → 1; z1 → 1; z2 → 3 | 258 |
| 7 | 127 | R C→B | N0 o | at N0: `∅` → `b^* p^* h^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 1 | 90 |
| 8 | 127 | R B→A | N2 b | at N1: `p^* h^*` → `q^* i^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 80 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---` and `python3 tools/ruledraft/deepview.py 1RB1LB_1RC1LD_1LA1RE_1RD0LA_0RB0RF_0RA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 3 rules, each for every value of its variables and any tape beyond its window; together they apply to 9974 of the 19998 observed consecutive visits.

- `visit_R_1` (3325 visits): `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 0 F> 0 0^inf` → `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 B> 1 0^inf`
- `visit_R_2` (3325 visits): `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 0 F> 0 0^inf` → `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 B> 1 0^inf`
- `visit_R_3` (3324 visits): `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 0 F> 0 0^inf` → `L 0 (110110110)^v2 1 1 0 1 1 0 1 1 0 1 1 0 (111)^v1 1 1 1 1 1 1 1 1 1 1 1 1 1 1 0 1 1 0 B> 1 0^inf`
