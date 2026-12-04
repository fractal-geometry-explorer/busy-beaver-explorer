# Affine (multiplying) cycle rules in `rleaccel_rec.py` (2 Dec 2026)

`tools/py/bbtools/rleaccel_rec.py` used to keep a proved cycle rule only when every counted run length changed by a
constant per cycle. Ligocki's `Quick_Sim` also keeps rules such as x → 2x + 1, which jump whole doubling phases. The
accelerator now keeps those too.

**What a rule may be.** When the symbolic replay of one cycle ends with every counted length a linear combination
x_v' = Σ_u M[v][u]·x_u + b_v with nonnegative integer coefficients, the rule is kept if every length provably stays at
or above the minimum the proof needed: a *counter* (x → x − c) fixes the number of cycles k, and every other row is
least at the minimums, so it is enough that the row's value there is at least the minimum. With no counter the rule
repeats forever, which is a non-halting verdict, as for additive rules.

**Exact step counts.** One cycle maps the vector of monomials of degree ≤ deg P (P the cycle's step polynomial, which
can be quadratic or more after rules of rules) linearly to itself. With an accumulator for P, k cycles are one power
of an integer matrix (`make_aff`, `aff_eval`), computed by repeated squaring. Lengths and step count are exact. A jump
is cut short so no length passes 2^20 bits (`bitcap`); if even one cycle would, the run stops and says so. Inside a
proof an affine rule is used only when its counters are concrete numbers; the other lengths may be symbolic and come
out as linear expressions with coefficients a^k.

**Which rules are kept by default.** `affine="exp"` (the default) keeps a rule only if its linear part grows
exponentially (an eigenvalue other than 0 and 1, tested exactly as M^n (M − I)^n ≠ 0). `affine="all"` also keeps the
polynomial ones (a length reset to a constant each cycle, or one length added to another). Those took the place of
better additive rules and made runs much slower: on 5 of the 14 holdouts where they appear the run got far less deep
in the same time (e.g. `1RB0RE_1LC0RA_1LA1LD_1LC1LF_0LC0LB_1LE---` at K 2 with the back symbol: 10^7234 without them, 10^31 with them,
5 s each). `affine="off"` keeps none. Command line: `--affine=exp|all|off`.

Affine rules are not combined with residue splits (#713): a split proof must still end with each length its own
variable plus a constant. A recorded run (`record=True`, for `rleaccel_lean`) does prove affine rules; `rleaccel_lean` writes them
(`r<i>_pow`, `r<i>_iter`), and `rleaccel_halt` uses them in halt certificates (`halt-certificates.md`).

## Checks

- `tools/tests/test_rleaccel_rec.py`: `test_affine_eval` compares matrix-power jumps with cycle-by-cycle iteration for 200
  random rules (rows with resets, mixing and doubling; step polynomials up to degree 2 with fractional coefficients),
  with numeric and with symbolic starting values. `test_affine_rule` runs the one machine where we found an exponential
  rule (below), applies the rule twice by hand from x = 379 and compares with the plain macro machine (no rules) at the
  same step count (100,675,555): same tape.
- The same rule was checked against a direct C run (one cell at a time, written for this check) at 1.0·10^8, 4.0·10^8 and
  1.6·10^9 steps, with the rule applied two cycles at a time: tape, state and head agree.
- Runs where polynomial affine rules were applied (`affine="all"`) were compared with direct C runs at six points
  each on four holdouts (up to 1.2·10^6 steps, up to 149 affine jumps): no mismatch.
- The BB(5) champion still halts at exactly 47,176,870 steps (K = 1, 2, 3, with and without the back symbol), and all
  earlier tests pass.

## Where exponential rules occur

- **The 608 holdouts** (`affine-sweep.tsv`: each machine at the block size and back-symbol setting the #708 sweep chose,
  5 s with `exp` and 5 s with `all`, run on 2 Dec before residue splits (#713) were merged): **no exponential rule on any machine**, so the default run is the same as before
  and no holdout record changes. No halt, no non-halting verdict, no error. Polynomial affine rules appear on 14
  machines (`all` column); none of them gained depth beyond timing noise.
- An earlier 2 s pass at K = 1, 2 (with and without back symbol) and 3b also found none.
- **Random machines**: among 20,000 random 4- to 6-state machines (20,000 macro steps each at K 1 and 2b) exactly one has an
  exponential rule: `1RB1LA_0RE1RF_---1RF_1LF0RE_1LE0LA_1LD0RE` at K 2 with the back symbol proves
  `11 <A 11 01 11^x 10  →  11 <A 11 01 11^(4x+15) 10` in 40x² + 406x + 1032 steps, from x = 379 at step 4·10^5. It has no
  counter, so the machine does not halt (the run stops after 163 macro steps with that verdict).

Why so rare: for a length to double *in place*, an inner rule must convert one run into twice its length in another
run, and the outer cycle must then bring that run back into the first run's slot with the same shape. In the holdouts
the doubled run usually lands in a different slot (the proof fails with "not own var" in 975 cases counted by the
parity-split work), or the inner rule's counter falls by 2 or 3 per cycle, which needs a residue split. So the
machinery is in place, but on its own it does not decide or deepen any holdout.
