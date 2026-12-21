# Draft rule table: `1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`

Batch decode pass of 2026-12-21 (item 20 of the 21 December brainstorm), family R15. Everything on this page is read off bounded runs by `tools/ruledraft/`; nothing here is proved. A rule below is a conjecture to prove (for example with `bbtools.symtm`) before it is used.

**Already recorded:** Phases: a block of l cells becomes about 3l/2, the parity of l steering a tail of digits whose own block is processed like a small copy of the run; 47 phases (3.4·10^18 steps) without a halt. Open. Deepest run so far: no halt in 1.22·10^175,810 steps (region-memo accelerator).

**Why a rule table is or is not there yet.** At 10^9 steps the visits to the tape ends follow 6 kinds of change, and the 10 most common cover 100% of them, so the run inside a phase is a short rule table (below). A visit often changes the tape far from the end the head came from (66% of visits change a word in the far half; median 3 words changed, 90th percentile 3): the interior is rewritten all the time, as in a gas of moving defects, not only at the ends. The accelerated run (rleaccel_rec, setting 3b) reached about 10^740 steps; between its phase starts there are 23 kinds of change in 34 phases, and 6 exponent laws of the common kinds are not affine in one or two old exponents (with residues up to 8).

## Direct run: visits to the tape ends

1e9 steps from blank tape; the last 20000 of 41234 visits (from step 230005549). **Verdict: drafted** (a short table covers the run). Kinds: 6 in 19998 consecutive same-side pairs; top 5 cover 100%, top 10 100%, kinds seen 3 or more times 100%. Cells not in repeated words: 0.0%.

Words: `a = 011`, `b = 1`

Last tape (from the left): `a^13272 b^1495`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 9997 | L C→F | N0 a, N1 b | at N0: `∅` → `1` | x0 at N0 → x0 + 1; x1 at N1 → x1 − 2 | 42, 54, 66, … |
| 2 | 9997 | L F→C | N1 a, N2 b | at N0: `1` → `∅` | x0 at N1 → x0 + 1; x1 at N2 → x1 − 2 | 32, 44, 56, … |
| 3 | 1 | L F→C | none | at N0: `1 a^* b^* 0 b^*` → `a^*` | z0 → 9345 | 56060 |
| 4 | 1 | L C→E | none | at N0: `a^*` → `10 b^*` | z0 → 28037 | 74768 |
| 5 | 1 | L E→E | N1 b | at N0: `10` → `b^* a^*` | x0 at N1 → x0 − 6; z0 → 2; z1 → 3 | 37 |
| 6 | 1 | L E→F | N1 a, N2 b | at N0: `b^*` → `1` | x0 at N1 → x0 + 2; x1 at N2 → x1 − 2 | 31 |

## Accelerated run: macro tapes at the ends

`rleaccel_rec` with setting `3b` (block size and back symbol chosen by its probe), 95948 macro steps, about 10^740 machine steps, ended by budget. Each token is a run of one 3-cell block. 4000 end visits (10^498 to 10^740 steps); 154 kinds of change, top 10 cover 47%.

Blocks: `a = 101`, `b = 111`, `c = 100`, `d = 110`, `e = 001`, `f = 011`, `g = 010`

Last tape: `f^11601824487244281741048988000059410558503170850468106753496343923271191496271879843950888195399265047648896227522925745308256873254957346916784647273154971445363932017146269767479627658261062122315058223763854185314899958713851647295798353485042102428971901245287648978890998380537179739980902561479889681133184134762264088599763091153721085337489584851564767270855787179 b^1 f^1 b^410 f^1`

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 405 | L E→C | N1 b | at N0: `a^*` → `d^*` | x0 at N1 → ? (Δ −~1e369..-1); z0 → ? (4..~1e369) | 48, ~1e250, ~1e251, … |
| 2 | 365 | L F→E | N1 b | at N0: `f^*` → `a^*` | x0 at N1 → ? (Δ −~1e368..-1); z0 → ? (5..~1e369) | 51, ~1e251, ~1e251, … |
| 3 | 308 | L C→F | N1 b | at N0: `d^*` → `f^*` | x0 at N1 → ? (Δ −~1e368..-2); z0 → ? (5..~1e370) | 51, ~1e250, ~1e251, … |
| 4 | 137 | L F→E | none | at N0: `f^* b^*` → `a^*` | z0 → ? (~1e250..~1e369) | ~1e251, ~1e252, ~1e253, … |
| 5 | 126 | L C→F | none | at N0: `d^* b^*` → `f^*` | z0 → y0 + 3/2·y1 | ~1e250, ~1e250, ~1e252, … |
| 6 | 118 | L D→E | N0 b | at N0: `∅` → `a^*` | x0 at N0 → ? (Δ −~1e369..-1); z0 → ? (3..~1e369) | 32, ~1e498, ~1e503, … |
| 7 | 116 | L C→C | N1 b | at N0: `a^*` → `d^*` | x0 at N1 → ? (Δ −~1e366..-1); z0 → ? (3..~1e366) | 37, ~1e514, ~1e517, … |
| 8 | 108 | L F→F | N1 b | at N0: `g^*` → `f^*` | x0 at N1 → ? (Δ −~1e369..-2); z0 → ? (4..~1e369) | 37, ~1e501, ~1e502, … |

**Phase level, side L.** 28 phase starts, 16 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 3 | L F→C | none | at N0: `f^* b^* a^* c^*` → `d^* b^* f^*` | z0 → ? (~1e253..~1e353); z1 → 8; z2 → 1 | ~1e507, ~1e676, ~1e708 |
| 2 | 3 | L C→C | N0 d |  | x0 at N0 → ? (Δ ~1e260..~1e264) | ~1e521, ~1e522, ~1e528 |
| 3 | 3 | L F→C | none | at N0: `f^* b^* a^* c^*` → `d^* b^* d^*` | z0 → ? (~1e278..~1e329); z1 → ? (8..7052); z2 → 2 | ~1e557, ~1e591, ~1e659 |
| 4 | 3 | L F→F | N0 f, N1 b |  | x0 at N0 → ? (Δ ~1e318..~1e341); x1 at N1 → ? (Δ -111..291) | ~1e638, ~1e645, ~1e683 |
| 5 | 2 | L C→F | none | at N0: `d^* b^* f^*` → `f^* b^* a^* c^*` | z0 → ? (~1e288..~1e339); z1 → 118; z2 → 1; z3 → 1 | ~1e578, ~1e679 |
| 6 | 2 | L F→F | N0 f |  | x0 at N0 → ? (Δ ~1e295..~1e340) | ~1e590, ~1e682 |

**Phase level, side R.** 8 phase starts, 7 kinds of change between them.

| # | count | side, states | exponents moved | rewrite | laws | steps |
|---|---|---|---|---|---|---|
| 1 | 1 | R A→A | N0 c |  | x0 at N0 → x0 + ~1e258 | ~1e518 |
| 2 | 1 | R A→B | none | at N0: `c^*` → `a^* e^*` | z0 → 1; z1 → ~1e262 | ~1e526 |
| 3 | 1 | R B→B | N0 e |  | x0 at N0 → x0 + ~1e283 | ~1e567 |
| 4 | 1 | R B→A | none | at N1: `a^* e^*` → `c^*` | z0 → ~1e300 | ~1e601 |
| 5 | 1 | R A→B | none | at N0: `c^*` → `e^*` | z0 → ~1e325 | ~1e652 |
| 6 | 1 | R B→A | none | at N0: `e^*` → `c^*` | z0 → ~1e332 | ~1e664 |

Positions: `N<j>` the j-th token from the end the head is at, `F<j>` from the other end, `M` inside. `x<i>` are the old exponents that move, `y<i>` the old exponents of the rewritten words, `z<i>` the new ones. Regenerate: `python3 tools/ruledraft/ruledraft.py 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA` and `python3 tools/ruledraft/deepview.py 1RB1LC_1LC0RF_0LF1LD_0LE---_1RF1LC_1LE0RA`.

## Visit rules proved in Lean

`lean/VisitRules.lean` (generated by `tools/ruledraft/autoprove.py`): 4 rules, each for every value of its variables and any tape beyond its window; together they apply to 19995 of the 19998 observed consecutive visits.

- `visit_L_1` (6633 visits): `0^inf C> (011)^v0+2 (1)^v1+2 0^inf` → `0^inf F> 1 (011)^v0+3 (1)^v1 0^inf`
- `visit_L_2` (3364 visits): `0^inf C> (011)^v0+2 (1)^v1+2 0 R` → `0^inf F> 1 (011)^v0+3 (1)^v1 0 R`
- `visit_L_3` (6634 visits): `0^inf F> 1 (011)^v1+2 (1)^v2+2 0^inf` → `0^inf C> (011)^v1+3 (1)^v2 0^inf`
- `visit_L_4` (3364 visits): `0^inf F> 1 (011)^v1+2 (1)^v2+2 0 R` → `0^inf C> (011)^v1+3 (1)^v2 0 R`
