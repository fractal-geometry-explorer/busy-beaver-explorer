# Draft rule table: `1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** One block of ones X grows by about 3/2 per cycle (converted to X/3 pairs 110, absorbed two at a time for +9 each), X' = (3X + c)/2 with c set by X mod 6 and a slowly growing tail; halting condition not understood. Deepest run so far: no halt in 6.59·10^203,023 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 13 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). Changes stay near the ends (only 3% of visits reach the far half; median 3 words changed). The accelerated run (rleaccel_rec, setting 6b) reached about 10^866 steps.

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 29703 visits (from step 114468079). **Verdict: mostly** (a short table covers most of the run, with rare exceptions). Kinds: 13 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 011`

Last tape (from the left): `00 a^23660 b^7021 10 a^5 b^5 1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9995 | L C→F | N2 a | at N0: `1 b^*` → `00` | x0 at N2 → x0 + 5 | 10 |
| 2 | 9983 | L F→C | N1 a, N2 b | at N0: `00` → `1 b^*` | x0 at N1 → x0 + 4; x1 at N2 → x1 − 2; z0 → 2 | 121, 247, 301, … |
| 3 | 3 | L B→B | N1 b | at N0: `10` → `100 a^* 0 a^*` | x0 at N1 → x0 − 3; z0 → 3; z1 → 11 | 91 |
| 4 | 3 | L B→C | N3 a | at N0: `100` → `1 b^*` | x0 at N3 → x0 + 3; z0 → 2 | 73 |
| 5 | 3 | L F→C | N3 a, N4 b | at N0: `00 a^* 0` → `1 b^* a^* b^*` | x0 at N3 → x0 − 11; x1 at N4 → x1 − 1; z0 → 2; z1 → 9; z2 → 4 | 117 |
| 6 | 3 | L F→C | N3 a | at N0: `00 a^*` → `1` | x0 at N3 → x0 + 27 | 175 |
| 7 | 2 | L F→C | none | at N0: `00 a^* b^* 10` → `1 b^* a^* 0 a^* 0` | z0 → 2; z1 → ? (24537..36822); z2 → 3 | 147235, 220945 |
| 8 | 1 | L F→C | none | at N0: `00 a^* b^* 1` → `1 b^* a^* 0 a^*` | z0 → 2; z1 → 16347; z2 → 3 | 98095 |
| 9 | 1 | L F→B | N3 a | at N0: `00 a^* 0` → `10 b^* 10` | x0 at N3 → x0 + 3; z0 → 5451 | 43663 |
| 10 | 1 | R B→D | N3 b | at N2: `010 a^* 01` → `0101 b^* 1` | x0 at N3 → x0 + 2730; z0 → 3 | 200876458 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `6b` (block size and back symbol chosen by its probe), 114395 macro steps, about 10^866 machine steps, ended by budget. Each token is a run of one 6-cell block. 4000 end visits (10^599 to 10^866 steps); 315 kinds of change, top 10 cover 33%.

Blocks: `a = 101101`, `b = 110111`, `c = 111111`, `d = 110110`, `e = 111000`, `f = 100111`, `g = 111110`, `h = 001111`, `i = 011011`, `j = 011101`, `k = 011110`, `l = 111011`, `m = 110011`, `n = 011111`, `o = 101110`, `p = 101111`, `q = 111101`, `r = 010110`, `s = 100000`, `t = 011100`, `u = 000001`, `v = 010101`, `w = 000010`, `x = 110000`, `y = 111100`, `z = 000101`

Last tape: `m^1 c^5581076717975052576826373831897861152754754014091575568946269077114700689260438603075857349705863563962652632756273027962332438339086402723036371546006321253840229010180456494100673073047854941990609847503119703878741303513038613840501056198265769937230100681767917249728398690407466348943451884445592047045302513632696994050647997839525365250706974286908755101076841122081828112528705206426108790626790931671542111976691354640011152 j^1 q^1 o^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 142 | L C→E | N0 i | at N0: `∅` → `b^* n^* c^*` | x0 at N0 → x0 − 2; z0 → 1; z1 → 1; z2 → 1 | 90 |
| 2 | 142 | L E→A | N3 i | at N0: `b^* n^* c^*` → `m^* c^* i^* l^*` | x0 at N3 → x0 − 1; z0 → 1; z1 → 2; z2 → 2; z3 → 1 | 210 |
| 3 | 140 | L A→A | N1 c, N4 i | at N2: `i^*` → `∅` | x0 at N1 → ? (Δ 3..~1e431); x1 at N4 → ? (Δ −~1e431..-1) | ~1e380, ~1e406, ~1e415, … |
| 4 | 130 | L C→B | N1 a | at N0: `f^*` → `h^* j^* c^* q^*` | x0 at N1 → x0 − 2; z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 90 |
| 5 | 130 | L B→B | none | at N1: `j^* c^* q^*` → `c^* q^* a^* p^*` | z0 → 1; z1 → 1; z2 → 1; z3 → 1 | 200 |
| 6 | 129 | L A→C | N2 c | at N0: `a^* b^*` → `f^* g^*` | x0 at N2 → x0 + 1; z0 → 1; z1 → 1 | 80 |
| 7 | 129 | L C→C | N3 d | at N1: `g^* c^*` → `c^* d^* g^*` | x0 at N3 → x0 − 1; z0 → 3; z1 → 1; z2 → 1 | 258 |
| 8 | 128 | L F→A | N1 d | at N0: `k^*` → `a^* b^* c^*` | x0 at N1 → x0 − 1; z0 → 1; z1 → 1; z2 → 1 | 86 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---` and `python3 tools/ruledraft/deepview.py 1RB1LE_1LC1RC_1LA1RD_1LD0RB_0LC0LF_0LB---`.

Visit rules found by the auto-prover but dropped because Lean timed out on them (2,000,000 heartbeats): `visit_L_1`, `visit_L_2`, `visit_L_3`, `visit_L_4`.
