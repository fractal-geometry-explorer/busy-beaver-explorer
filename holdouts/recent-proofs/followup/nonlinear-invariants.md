# nonlinear-invariants: polynomial and logarithmic invariants on the Lean-proved counter maps (4 December 2026)

Item 22 of `notes/next-30-20261204.md`: after `horn-solvers.md` found only linear and congruence invariants (and
none that excludes a halt), try invariants with polynomial or log-ratio terms, found by SOS or Positivstellensatz.
**Result: for four machines Lean now proves that no such invariant exists, and the sampled screen finds none on six
more maps.** No machine's status changes; four machines get a new kernel-checked "no tame invariant" theorem.

## The obstruction (Lean, kernel)

A non-halting proof by invariant is a set I of map states that contains the start, that the map never leaves, and
on which the map never halts. Call a set of numbers *tame mod M* if, on every residue class mod M, membership is
from some point on always true or always false. Every Boolean combination of congruences mod M and polynomial sign
conditions is tame (a polynomial has finitely many roots), and so is everything definable with real polynomials,
logarithms and exponentials (o-minimal sets are finite unions of points and intervals on a line). SOS and
Positivstellensatz certificates, with or without congruence case splits, only ever produce tame sets.

If the halting basin on a line contains a family that meets every residue class mod M at arbitrarily large values,
a tame closed set is bounded on that line (`Tame.bounded_of_tame`, `tools/lean/TM/Tame.lean`). The families here are
`c·2^k − k − d`, which meet every residue class mod every M (the classic fact that 2^k − k does; Lean checks every
M ≤ 64 from explicit witnesses, `tools/py/tame_witnesses.py check` every M ≤ 1000). So if the orbit visits the line
at unbounded values, no tame invariant exists.

| machine | line and basin family | theorem | hypothesis |
|---|---|---|---|
| 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE | all n; h_k = 5·2^k − k − 6 | `no_tame_invariant`, `no_poly_invariant` | none (each non-halting step goes up, `grows`) |
| 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE | all n; h_k | the same | none |
| 1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE | N = 2n + 2; 2h_k + 2 | the same (via `TameOn.comp_affine`) | none |
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD | (x, 1, 0): 2^(k+3) − k − 5; (x, 3, 0): 5·2^(k+1) − k − 6 | `no_tame_invariant`, `no_poly_invariant1` | the R steps land at unbounded x (true in every round computed; if false the orbit meets these lines finitely often) |

All `#print axioms`: propext, Classical.choice, Quot.sound; `decide +kernel` only. The statements fix M ≤ 64
because the residue coverage is checked from witnesses; the general M is the classic lemma, not formalised.

What the theorem does not cover, and what a proof would therefore have to use: conditions that never settle along a
residue class. The natural ones here depend on the position of n inside its level (x = v/(5·2^k) ∈ [0, 1) for the
first three, where the map is the doubling-like x → 3x or (3x − 1)/2 and the halt is landing exactly on 0), or
periodically on the level floor(log2 n). `py/trapsize.py` (first machine) and `py/residues.py` (G13) already tried
finite-resolution versions of those and found every abstract state reaches a halt. So item 22 is closed for these
four machines: "low odds" is now "impossible for the template".

## The sampled screen (computed)

`tools/chc/nonlin.py screen` samples the orbit (rule changes plus a subsample, up to 10^12) and the halting basin (a
box run forward to a halt, and a backward Z3 preimage search from halting states at scales 10 to 10^12; every basin
point is checked forward to an actual halt), then asks for each template whether some member is ≥ 0 on every orbit
point and < 0 on every basin point. Template: per residue class of all variables mod M (flag variables kept exact),
a polynomial of degree ≤ d in the variables (`poly`) or in log(1 + v) (`log`). `NO` = for at least one class an
exact certificate exists (nonnegative weights, summing to 1 on each side, with equal weighted feature vectors; for
`poly` re-solved and verified in rational arithmetic, for `log` in floating point), so no invariant of the template
exists. `sep` = a separator exists on these samples (not an invariant; the basin samples are thin). `?` = the float
LP found a certificate that the exact re-solve could not confirm.

| map (Lean file) | orbit / basin points | poly, mod 1, 2 | poly, mod 3–6 | log, mod 1–6 |
|---|---|---|---|---|
| 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD, `MapThm.lean` `mstep` (s exact) | 6,005 / 394 | NO for d ≤ 4 | mod 4: NO for d ≤ 4 | NO for d ≤ 4 (mod 1, 2, 4) |
| 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC, `Map.lean` `f` | 162 / 7,930 | NO for d ≤ 4 (mod 1 d = 2: ?) | NO for d ≤ 4 | NO for d ≤ 4 |
| 1RB1RB_1LC0RE_---1LD_0RA1LB_1RA1LF_0LE1LE, `Round.lean` `next` (J exact) | 124 / 1,210 | NO for d ≤ 3 | mod 3: NO for d ≤ 3; mod 4: NO for d ≤ 2 | NO for d ≤ 3 |
| 1RB1LF_0RC1RD_1LA1LD_1LE0RA_---1LC_0LA1LA, `Map.lean` `mapc` | 108 / 49,226 | NO for d ≤ 3; d = 4: ? | NO for d ≤ 3; d = 4: ? | NO for d ≤ 4 |
| 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB, `Map.lean` `f` | 170 / 2,187 | mod 1: NO for d ≤ 4; mod 2: NO for d ≤ 2 | NO for d = 1; sep for d ≥ 2 | mod 1, 2: NO for d ≤ 3; mod ≥ 3: NO for d = 1, sep above |
| 1RB1LD_1RC1RE_0LA1LB_0LD1LC_1RF0RA_---0RC, `Round.lean` `next` | 87 / 579 | mod 1: NO for d ≤ 2; mod 2: NO for d = 1; ? above | mod 3: NO for d = 1; otherwise ? | mod 1, 2: NO for d ≤ 2; sep above |

Reading: on the first four maps no low-degree polynomial or log-polynomial invariant exists even with congruence
splits; on the last two the screen is limited by how few basin points the backward search finds (their halting sets
are small residue conditions, `p = 2 and 3 | r` and `m ≡ 2 (mod 3), k = 0`, whose preimages are sparse), so "sep"
there says nothing about invariants. For these two maps the route that worked above would need a line that the
orbit revisits with an explicit basin family on it; their Lean maps reset one counter (r = 1 and r = 2; k small),
but the basin on those lines has no closed form yet.

Not done: SOS / Positivstellensatz search proper. It is pointless where a certificate (or the theorem) already shows
no member of the template separates the orbit from the basin, which covers every template a solver could return
here up to degree 4.

## Reproduce

```sh
. /etc/profile.d/lean.sh
tools/lean/check.sh
for d in 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD 1RB0LD_1LC0RA_1RA1LB_1LA1LE_1RF0LC_---0RE \
         1RB1LC_1RC0LD_1LA0RB_1LB1LE_1RF0LA_---0RE 1RB1RE_1LC0RA_1RD0LB_1LB1RC_1LF0RD_---0LE; do holdouts/$d/lean/check.sh; done
python3 tools/py/tame_witnesses.py check 5 1 7 1000     # h_k meets every residue class mod M <= 1000
pip install z3-solver scipy numpy
python3 tools/chc/nonlin.py screen 1RB---_1RC1LE_0RD0RF_0RE0LA_1LF0LB_1LA1LD --bounded 2 --orbit 3000000 --cap 1e12 \
    --box 40 --depth 30 --K 2 --front 100000 --dmax 4 --mods 1,2,4          # ~5 min
python3 tools/chc/nonlin.py screen 1RB0RB_1LC1RE_1LF0LD_1RA1LD_1RC1RB_---1LC --orbit 3000000 --cap 1e12 --box 300 \
    --depth 30 --K 3 --front 5000 --dmax 4 --mods 1,2,3,4,6                  # ~5 min
```
