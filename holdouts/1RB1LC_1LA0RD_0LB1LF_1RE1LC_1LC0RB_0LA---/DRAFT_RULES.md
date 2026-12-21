# Draft rule table: `1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** A block of N ones at the left is turned, 4 ones into two words 110 per round trip, and rebuilt about 3/2 as long: a Collatz-like map N → (3N + c)/2 with c set by N mod 4, a one-bit prefix and a word growing at the right end; halting not reduced yet. Deepest run so far: no halt in 1.37·10^176,050 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 6 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (100% of visits change a word in the far half; median 3 words changed, 90th percentile 3): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 3b) reached about 10^630 steps; between its phase starts there are 19 kinds of change in 28 phases, and 2 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 44506 visits (from step 344333270). **Verdict: drafted** (a short table covers the run). Kinds: 6 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 1`, `b = 011`

Last tape (from the left): `1 b^8717 a^18441`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9997 | L B→C | N1 b, N2 a | at N0: `1` → `∅` | x0 at N1 → x0 + 1; x1 at N2 → x1 − 2 | 32, 44, 56, … |
| 2 | 9997 | L C→B | N0 b, N1 a | at N0: `∅` → `1` | x0 at N0 → x0 + 1; x1 at N1 → x1 − 2 | 42, 54, 66, … |
| 3 | 1 | L B→C | none | at N0: `1 b^* a^*` → `b^*` | z0 → 11957 | 71738 |
| 4 | 1 | L C→A | none | at N0: `b^*` → `10 a^*` | z0 → 35873 | 95664 |
| 5 | 1 | L A→A | N1 a | at N0: `10` → `a^* b^*` | x0 at N1 → x0 − 6; z0 → 2; z1 → 3 | 37 |
| 6 | 1 | L A→B | N1 b, N2 a | at N0: `a^*` → `1` | x0 at N1 → x0 + 2; x1 at N2 → x1 − 2 | 31 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 80263 macro steps, about 10^630 machine steps, ended by budget. Each token is a run of one 3-cell block. 4000 end visits (10^378 to 10^630 steps); 152 kinds of change, top 10 cover 46%.

Blocks: `a = 101`, `b = 111`, `c = 110`, `d = 011`, `e = 010`, `f = 100`, `g = 001`

Last tape: `a^756587339391479093896166245040909400342159752503603796258748156459283426940433668618145658620065183037720800338027433824157132393684455127531116223155399883046918702136011694849943824601565545088972065954034646484197128038417662749630131756604372224070151226762340445439222434551332188330711456703786026779426715487 b^1 d^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 391 | L A→C | N1 b | at N0: `a^*` → `c^*` | x0 at N1 → ? (Δ −~1e314..-1); z0 → ? (4..~1e314) | 48, ~1e190, ~1e190, … |
| 2 | 337 | L B→A | N1 b | at N0: `d^*` → `a^*` | x0 at N1 → ? (Δ −~1e314..-1); z0 → ? (5..~1e314) | 51, ~1e190, ~1e191, … |
| 3 | 285 | L C→B | N1 b | at N0: `c^*` → `d^*` | x0 at N1 → ? (Δ −~1e313..-2); z0 → ? (~1e189..~1e313) | ~1e190, ~1e190, ~1e192, … |
| 4 | 151 | L B→A | none | at N0: `d^* b^*` → `a^*` | z0 → y0 + 2 | ~1e190, ~1e190, ~1e192, … |
| 5 | 130 | L C→B | none | at N0: `c^* b^*` → `d^*` | z0 → y0 + 3/2·y1 | ~1e191, ~1e191, ~1e192, … |
| 6 | 121 | L C→C | N1 b | at N0: `a^*` → `c^*` | x0 at N1 → ? (Δ −~1e308..-1); z0 → ? (3..~1e308) | 37, ~1e385, ~1e386, … |
| 7 | 117 | L F→A | N0 b | at N0: `∅` → `a^*` | x0 at N0 → ? (Δ −~1e311..-1); z0 → ? (3..~1e312) | 32, ~1e383, ~1e383, … |
| 8 | 113 | L A→A | N0 a, N2 b | at N1: `d^*` → `∅` | x0 at N0 → ? (Δ 3..~1e314); x1 at N2 → ? (Δ −~1e313..-1) | 37, ~1e379, ~1e384, … |

**Phase level, side L.** 21 phase starts, 12 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 4 | L B→C | none | at N0: `d^* b^* a^* f^*` → `c^* b^* d^*` | z0 → ? (~1e199..~1e280); z1 → 4; z2 → 1 | ~1e400, ~1e465, ~1e481, … |
| 2 | 3 | L C→A | none | at N0: `c^* b^* d^*` → `a^* b^* c^*` | z0 → ? (~1e204..~1e284); z1 → 3; z2 → 2 | ~1e410, ~1e497, ~1e569 |
| 3 | 2 | L C→B | none | at N0: `c^* b^* d^*` → `d^* b^* a^* f^*` | z0 → ? (~1e237..~1e274); z1 → 3; z2 → 1; z3 → 1 | ~1e475, ~1e548 |
| 4 | 2 | L A→C | N1 b | at N0: `a^*` → `c^*` | x0 at N1 → x0 + 5; z0 → ? (~1e261..~1e288) | ~1e523, ~1e578 |
| 5 | 2 | L C→A | none | at N0: `c^* b^* c^*` → `a^* b^* d^*` | z0 → ? (~1e295..~1e297); z1 → 3; z2 → 1 | ~1e591, ~1e596 |
| 6 | 1 | L A→C | none | at N0: `a^* b^* c^*` → `c^* b^* a^* f^*` | z0 → ~1e206; z1 → 3; z2 → 1; z3 → 1 | ~1e413 |

**Phase level, side R.** 9 phase starts, 7 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 2 | R D→D | N0 f |  | x0 at N0 → ? (Δ ~1e258..~1e290) | ~1e517, ~1e581 |
| 2 | 1 | R B→E | none | at N0: `e^*` → `a^* g^*` | z0 → 1; z1 → ~1e212 | ~1e424 |
| 3 | 1 | R E→E | N0 g |  | x0 at N0 → x0 + ~1e216 | ~1e433 |
| 4 | 1 | R E→D | none | at N1: `a^* g^*` → `f^*` | z0 → ~1e242 | ~1e486 |
| 5 | 1 | R D→D | N0 f | at N0: `∅` → `e^*` | x0 at N0 → x0 + ~1e251; z0 → 1 | ~1e504 |
| 6 | 1 | R D→E | none | at N1: `e^* f^*` → `g^*` | z0 → ~1e301 | ~1e604 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---` and `python3 tools/ruledraft/deepview.py 1RB1LC_1LA0RD_0LB1LF_1RE1LC_1LC0RB_0LA---`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 2 rules, each for every value of its variables and any tape beyond its window; together they apply to 19995 of the 19998 observed consecutive visits.

- `visit_L_1` (9998 visits): `0^inf B> 1 (011)^v1+2 (1)^v2+2 0^inf` → `0^inf C> (011)^v1+3 (1)^v2 0^inf`
- `visit_L_2` (9997 visits): `0^inf C> (011)^v0+2 (1)^v1+2 0^inf` → `0^inf B> 1 (011)^v0+3 (1)^v1 0^inf`
