# The replacement ("trim") lemma for 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD---: statements and status

Setting: the abstract configuration is `items (10)^a 000 (10)^b B>`. Items are listed MSB first, so the end of the list
is next to the head. `fstep` advances in closed form to the next special sweep (`counter.next_special`/`fast_forward`
on the bottom run of plain digits), then applies one rule of `absm.step`. The trim cut `c` is the first index ≥ 6 whose
digit has u, v ≥ 2^30. The low region is `it[c:]`. In the untrimmed run it is the lower part of one long bottom run of
plain digits (the whole tape below 4 structured items at the top).

## Reading of absm.step: what a rule touches

Let i be the blocker index: the first item, from the end of the list, that is not a d1 digit with u ≥ 2 and v ≥ 1.
`os` is the run of such d1 digits below it.

- carry, drop, drop-a: the result is `it[:i] + (new digits built from it[i] and os)`. Items above i are unchanged.
  a and b get +1 and +2 (drop-a also adds u+1 to a).
- wall (it[i] = d1(1,V)): `ins(it[:i]) + rebuilt os`. `ins` changes it[i-1] (v-1, then an M) or rewrites an M or Y
  at i-1. So items above i-1 are unchanged. a becomes b+3 and b becomes 1.
- M rules (it[i] = M): these look at it[i-1] and, for O-M1/WM1, walk up through d1 digits with u ≥ 2 to it[jj].
  They change it[jj] and everything below it.
- O-Z, O-top: like wall, at i.

## L1 (locality)

If the special sweep's blocker i is at least c+2 and the rule is carry, drop or wall, then `it[:c]` is unchanged.
The new a, b differ from the old ones only by the rule's own small change (+1/+2) or the reset (b+3, 1).

Proof: read off the list above. A wall at i changes it[i-1] ≥ c+1, and carry/drop changes nothing above i.
(M rules cannot occur in the low region unless an M is created there. Only a wall creates one, and walls need a digit
with u = 1. That does not happen in the low region in the measured runs; see L3.)

Data: in 12,000 untrimmed sweeps from checkpoint 5000, every special sweep below the cut is a drop, at depth ≥ 199
(work/dropdepth.py).

**What L1 does not cover:** a, b. The reset `a = b + 3, b = 1` at a wall is what made a small in the first trim attempt.
Below the cut there are no walls (L3), so a and b only grow there. The trim then keeps them ≥ H.

## L2 (delivery)

When the bottom run overflows (every digit of it is passed, `why == 'overflow'`), the blocker is the lowest structured
item above the run. `Oout(os, A)` rebuilds the run, LSB first: `(1, v0+1, A)`, then `(0, y_q, x_{q-1}+1)` for q ≥ 1,
then `(0, 0, x_last+1)`. Here `(x_q, y_q) = (u_q - 1, v_q - 1)` are the old digits' values.
So new digit q uses old digit q's v and old digit q-1's u.

Consequence: every new digit strictly above the old cut position uses only old digits above the cut, except the one
directly above it, which takes `x_c + 1 = u_c` from the cut digit.
With the stand-in d1(H,H), that slot gets H. In the real run it gets the real u_c (≥ 2^30).
Everything at or below the old cut is rebuilt from low-region values (and from a, for the LSB digit).

Stand-in run (Round 10): every value that comes from the stand-in is H + c with |c| ≤ 2^14 in items and ≤ 2^17 in a, b,
and all comparisons are decided the same for every H > 7·10^9.

**Open point in L2, now settled for this run** (work/symh/symrun2.py, ss.txt): over all 4,468,397 sweeps the rules and
fast_forward never compare two H-derived values with each other (0 of 30.4M comparisons; the trim's own a, b reset
excluded). Every comparison is a huge value against a small number, so each huge value could be replaced by a
different number ≥ 7·10^9 + 2^17 without changing a single decision. Original concern: in the stand-in run all leaked values derive from one H.
In the real run, they are *different* huge numbers. If the stand-in run ever compares two H-derived values (H + c1 vs
H + c2), its outcome depends on c1, c2. The real outcome would then depend on the real values, and L2 fails.
If no such comparison occurs, independent huge values give the same trajectory.

## L3 (fuel)

Needed: (a) no wall (digit with u ≤ 1) and no drop at depth 0 or 1 below the cut ever occurs in the real low region;
(b) a and b stay huge.

Data:
- the 3 digits under the cut never go below 2^28;
- drops happen only at the bottom of the run, where freshly built digits have huge u and v = 2..5 (work/growth.py);
- in the run, u is never small anywhere in the low region.

Proof idea: TM10's INV. A digit at depth d from the top of the bottom run is passed about once every 2^d carries.
The run overflows (and is rebuilt with fresh values from a) after 2^n - X carries. The top digits therefore lose at most a
few units of v between rebuilds, and the rebuild refills them from huge values.

## Measurements for L3 (fuel), untrimmed run, 8,000 sweeps from checkpoint 5000 (work/fuel.py)

- Every item in the low region is a plain digit. There are no M, Y or I items there, so no M rule fires there.
- The smallest u in the low region is ≥ 2^31, so no wall forms below the cut.
- a and b are **not** always huge in the real run: a wall above the cut resets b to 1 (and a to b+3).
  Then `fast_forward` adds K and 2K, where K is the number of plain carries up to the next special. In the real run
  K ≈ 2^(length of the bottom run), about 2^441. So a and b are huge again before any rule reads them.
  In the trimmed run K is small, and the trim's `a, b ≥ H` reset stands in for this.
- L3 therefore has to say: **whenever a rule reads a or b** (Oout's A, wall's b+3), the value is ≥ 2^30. A rule reads
  them only at an overflow or a wall, and those come after a fast_forward with K ≥ 2^(run length - O(1)).
  That holds because the next special is at the earliest the run's overflow or a wall/drop high in the run.
  To check: the K before each a/b-reading rule.
- work/kmin.py (8,000 untrimmed sweeps): whenever a rule fires (wall, O-M0, O-M1, drop), both a and b are ≥ 2^442.
  So in the measured stretch, a rule never reads a small a or b. This matches the trim's `a, b ≥ H` reset.

## L3 working notes (7 Dec, evening)

Overflow rebuild, exact (LSB first, run digits d_q = (k_q, u_q, v_q), all d1 with u ≥ 2, v ≥ 1 at that moment):
new_0 = (1, v_0, a), new_q = (0, v_q − 1, u_{q−1}) for q ≥ 1, plus (0, 0, u_{n−1}) on top (a wall then removes the top one).
So v moves into u at the same position, and u moves one digit up into v. Then fast_forward adds about K/2^(q+1)
to u_q and subtracts about K/2^q from v_q, with K ≈ 2^(run length).

work/conv.py (first 12 fsteps from checkpoint 5000): the top of the bottom run alternates between two fixed patterns
(the wall ↔ O-M cycle). The values that change are in the deep part, all ≈ 2^440 there.
Drops happen where a v at the bottom gets small.

To do: turn the shift structure into an invariant. Candidate: for every digit at run depth m ≥ m0 (counted from the
top of the run), u, v ≥ 2^(m − c), with c fixed. The rebuild shifts u up one digit into v (from depth m+1 to depth m,
so the bound loses at most a factor 2). Then check that the fast_forward subtraction, about K/2^q = 2^(m) at depth m
from the top, cannot take v below 1 near the cut. Also check that it never makes the cut digits smaller than 2^28.
- Tested (work/inv.py, 6,000 sweeps): "u, v ≥ 2^(m−c) at run depth m" is **false**, even 100 digits from the bottom of
  the run. Deep values saturate around 2^440 (the size of a), while m goes up to 1,500.
- work/prof.py: at a typical moment, every value < 2^40 is in the top 25 digits of the run, which are above the cut.
- work/inv2.py (6,000 sweeps): values < 2^28 below the cut are v's of the form 2^j − 1 (3, 15, 31, 63, 127). They are
  left by the fast_forward subtraction, mostly within 15 digits of the bottom of the run, and they are where the drops
  happen. Rarely they sit higher: up to 445 digits above the bottom, but never closer than 200 digits below the cut.
- Refined target for L3: (i) small v's are born only at the bottom of the run; (ii) each one dies (drop) or is refilled
  before it can climb to the cut. We need the rate at which a small v climbs (one digit per rebuild, by the shift
  structure) against how fast it is used up (it loses about K/2^q per cycle), so that it dies within a bounded number
  of digits. The rare high ones (up to 445) must be explained: probably a drop merges u's and moves a remainder up.

## L3 notes, 8 Dec morning (work/trace_small.py, first 120 untrimmed fsteps)

- The one persistent value under 2^28 near the cut is a single v ≈ 2^27 at run depth ~30, right at the cut. It is the
  same value every step, flipping k between 0 and 1 and moving with the run length. It is the frozen middle level C1
  from Round 7. The trim cut sits just below or at it; that digit must be part of the kept top, not the low region.
  To do: check that the cut never moves above it.
- Every other small v is born at the bottom, at height h ≤ ~51 from the bottom of the run. It is a fast_forward
  remainder of the form 2^j − 1 (3, 15, 31, 63, 127, 4095, 16383, 65535, 2^20 − 1, …) and appears in a burst of drops
  (sweeps 113–118: K = 2^53, 2^51, 2^37, 2^25, 2^23, 2^5). Each burst is cleared within about 6 fsteps, and the run
  shrinks by one digit per drop.
- So the shape of L3 is: (i) bursts start where an earlier overflow left a digit whose fuel is less than its carry load
  K/2^q, which can only happen at height ≤ log2(fuel) above the bottom; (ii) each drop moves the burst down, never up.
  If (ii) holds as a rule-level fact (drop merges digit i into digit i−1 below it and rebuilds only the trailing run),
  then no small value ever climbs, and the cut, at height ≥ 400, is never reached.

## L3, 8 Dec: the fuel margin at the cut is about zero, so L3 is the real difficulty

- work/high.py: small v's also appear in the middle of the run (up to 272 digits above the bottom, 200 below the cut).
  They are made by fast_forward with a huge K (2^489, 2^789), at a digit whose fuel is close to its carry load. These
  are ordinary drops, not leftovers that climbed.
- work/margin.py (6,000 sweeps): log2(v) − (depth from the run top) at the cut digit and the 7 below it has minima
  0, −1, 0, −4, −4, 1, −1, 1. The load on a digit at depth m from the run top is about 2^m carries per overflow, so the
  digits at the cut have fuel of the same order as their load, not a big margin above it.
  So "the low region is huge, hence inert" is not literally true: whether a drop happens at the cut depends on exact
  fuel versus load. That is the TM10 INV question (v ≥ R + 1, with R the carries still to come), in the presence of
  this machine's rebuild rule.
- Conclusion: the trim lemma is not a side issue. It contains the core fuel invariant of the counter. The evidence
  that it holds along this run: the trim reproduced every top change we could check (symval, ratio.py), and no drop
  came within 199 digits of the cut in 12,000 untrimmed sweeps. A proof needs an INV-style invariant, per digit: fuel
  ≥ remaining load. This is the same open problem noted in the repo README's "For later".

## 8 Dec, after studying busycoq's Sk1Class2_v2 (TM10) invariant

- TM10's INV (verify/Sk1Class2_v2.v, lines 279–315): three phases A / B0 / B1 of per-digit conditions.
  - PA: fuel v ≥ Rd + 1, with Rd the carries still to come into the digit before the counter overflows, plus parity of
    ub = u + R (+1).
  - PB_k: ub ≥ 2^(p+k), with p = number of digits below, plus parity of v + bit.
  - Global conditions on a, b.
  - The phases rotate through the three overflow rules (Oz_AB, Oz_CA).
  The earlier test (Round 5, botinv.py) found that this INV fails verbatim on this machine's bottom run. The reason
  (Round 5): fuel exhaustion is not fatal here. Passing d1(u,1) gives d0(u,0), which the drop / O-Z / wall-Y rules
  handle, so drops are part of normal operation and an INV of the "never runs out" kind cannot hold everywhere.
- Leading-order balance (why the margin at the cut is ~0): every other fstep is a wall a few digits from the run top,
  and that wall rebuilds the run below it by the shift new_q = (0, v_q − 1, u_{q−1}). Let a digit at depth m below the wall
  have u ≈ α·2^m and v ≈ β·2^m. One cycle gives v_m ← u_{m+1} − 2^m and u_m ← v_m − 1 + 2^(m−1). For a steady state
  this forces β = 2α − 1 and α = β + 1/2, hence β ≈ 0. Fuel and load cancel at leading order, so survival is decided by
  the lower-order terms (the +1's and parities), exactly as in TM10. The measured margins (−4 … +1 in log2) agree.
- slack.py, my first attempt at "fuel minus carries to come", counted carries until the whole run overflows. That is
  wrong here: the run is rebuilt at the much earlier wall. A correct version must count carries until the next rebuild
  of that digit.
- Feasibility of brute force instead of a proof: the untrimmed exact run to the fatal sweep is out of reach. The run
  grows by ~0.09 digits per sweep, and values at depth q are ~2^q, so after ~6M sweeps the tape holds ~4·10^5 digits of
  up to ~4·10^5 bits each, about 10^11 bits of state. That is why the trim is needed, and why its lemma must be a
  proof.
- Plan:
  (1) Derive the exact one-cycle map of the run between consecutive walls (wall → overflow O-M0/O-M1 → wall), as
      formulas in (u_q, v_q, a, b, X).
  (2) Find the exact conserved/parity quantities (the analogue of PA/PB) by fitting on the untrimmed data near the cut.
  (3) Prove they imply "no drop within 2 digits of the cut" and that they are preserved.
- cycle.py, first look at the cycle map. The "bottom run" from split() still contains walls d1(1,V): one at run index 1
  and one about 17 digits down. The deeper one is used up and rebuilt every other fstep, which is the wall ↔ O-M
  alternation. Digits 20–30 below the top wall change only by their carry load per 2-fstep cycle:
  v −16 at depth 20, −512 at depth 25, −16,384 at depth 30, so about 2^(m−16) carries. Their fuel there is about 2^(m−2).
  So near the cut a digit lasts about 2^14 cycles before it needs a rebuild. Whether the rebuild always comes in time is
  exactly a TM10 PA-type condition, v ≥ R + 1 with R = carries to come before the segment holding the digit
  overflows. The segments are delimited by the walls inside the run, not by the run's ends.
- Next: redo slack.py per wall-delimited segment, with R = carries to come into the digit before its segment overflows,
  and look at min(v − R) for digits within 10 of the cut over a long stretch.
- slack2.py (4,000 sweeps): with R = TM10's Rd computed from the nearest wall above (u ≤ 1) down to the digit,
  v − R is about −2^30 at most digits near the cut (954–1,455 violations each). Yet no drop happens there. So either
  these digits are rebuilt long before R carries arrive (by the overflow below the lower wall every other fstep, which
  would make their real load only one cycle's worth), or my wall/segment bookkeeping is off: the lower wall exists
  only every other fstep, and cycle.py may have compared misaligned digits. **Unresolved; check first next time:**
  track one digit by identity across an fstep (follow the Oout/Oz index map exactly) instead of by position.

## 8 Dec 07:30: the low region is rebuilt every 1–2 fsteps (resolves the slack paradox)

- track.py: following a digit by its index from the LSB end, which walls and overflows preserve, shows that the digits
  at the cut are **rebuilt almost every fstep**: wall, O-M0, wall, O-M1, …, each time with fresh fuel. In 3,000 fsteps,
  2,674 rebuilds. The position-based comparisons (cycle.py, slack2.py) were misaligned, because the run grows at the
  LSB end and the cut's LSB index drifts (425 → 703 in 3,000 fsteps).
- l3.py (8,000 untrimmed fsteps):
  - every overflow-type rule (wall, O-M0, O-M1) has its blocker **above** the cut (0 exceptions), so it passes and
    rebuilds every digit from the cut down;
  - between two overflow-type rules there are at most 9 fsteps, all drops below the cut;
  - for the 6 digits from the cut down, log2(fuel) − log2(load of one fast_forward, K/2^q + 2) ≥ 11.
  So the cut digits never come near running out: they are refilled long before.
- New form of L3, all of it about the low region:
  (a) overflow-type blockers are always above the cut. In the trimmed run this is automatic, because the stand-in
      d1(H,H) can never be a blocker;
  (b) at most B fsteps between rebuilds of the low region (B = 9 seen);
  (c) after a rebuild, the digits from the cut down have fuel ≥ 2^(11 + log2 load).
  The fuel after a rebuild is new v_q = u_{q−1} and new u_q = v_q − 1 (the Oz shift). So (c) needs a lower bound on the
  old values one digit down, which is an inductive statement about the whole low region.
- Caution: along the shift, a value gains about K/2^(q+1) while it is a u and loses about K/2^q one level up while it is
  a v. These cancel at leading order, so the inductive lower bound must track exact terms. Next: fit the exact value
  map v_q(t+1 rebuild) in terms of values at t for digits near the cut.

## 8 Dec 07:45: fuel-to-load ratio λ and a candidate inductive invariant

- Define, for a digit at LSB index q at a big-K fstep, λ_v = v·2^q / K and λ_u = u·2^q / K. This is fuel measured in
  units of one cycle's carry load.
- lam.py (3,000 fsteps, every digit below the cut at every big-K fstep, 1.16M samples):
  - cut … cut+5: log2 λ_v ≥ 12 (median ~20), log2 λ_u ≥ 12;
  - deeper ("middle") and the bottom 30 digits: min log2 λ_v = 0 and λ_u ≥ 1/2, median 2^10 – 2^19. So λ ≈ 1 does occur,
    and that is where drops happen.
- Heuristic map along the Oz shift (a value moves from u at index q−1 to v at index q): the load unit at the new place
  is the old one divided by 2 relative to K, and one load is spent. So λ' ≈ 2λ − 1. The fixed point λ = 1 is
  repelling: a digit with λ < 1 drops soon, and one with λ ≥ 2 keeps λ ≥ 2 and grows as it climbs.
  This explains the 199+ gap between the drop sites and the cut.
- **Candidate invariant:** every digit with LSB index ≥ q* (q* a fixed distance below the cut) has λ_u, λ_v ≥ 2.
  Its preservation needs the exact one-cycle map of (u, v) with the floor terms of fast_forward and the alternation of
  a tiny K and a big K. Next: derive that map exactly from counter.fast_forward and absm's Oz, and check the inequality
  λ' ≥ 2λ − 1 − ε on the data.
- lammap.py, a first test of λ' ≥ 2λ − 1 between consecutive big-K fsteps, with indices matched by LSB index (q−1 → q):
  fails badly. For example λ_u ≈ 10^97 is followed by λ_v ≈ 10^6. The likely cause is bookkeeping again: every drop
  removes a digit and shifts the LSB index of everything above it by −1, and several drops can happen between two
  big-K fsteps. The test needs a drop-aware identity map, or better, the map derived symbolically from the rules
  rather than fitted. **Status: open.**

### Where L3 stands (8 Dec, 07:35)
Solid:
- overflow-type rules always act above the cut, so the low region is rebuilt every 1–9 fsteps;
- the cut digits' fuel is ≥ 2^11 loads (8,000 untrimmed fsteps);
- drops stay ≥ 199 digits below the cut (12,000 fsteps).

Not yet:
- an inductive invariant proving these for all 4.47M fsteps. The λ picture (λ → 2λ − 1) is the most promising
  mechanism, but it is not yet confirmed by an index-correct test.

## 8 Dec 07:50: proof sketch of L3 via the fuel/load ratio (derived from the rules, not fitted)

Notation: digits are indexed from the LSB end (q). One fstep = fast_forward by K, then one rule. While a digit is not
rebuilt, fast_forward changes it by v −= c_q and u += up_q, with c_q = ⌊(X+K)/2^q⌋ − ⌊X/2^q⌋ ∈ {⌊K/2^q⌋, ⌈K/2^q⌉} and
up_q ∈ {⌊K/2^(q+1)⌋, ⌈K/2^(q+1)⌉} (counter.fast_forward). A rebuild (overflow-type rule, always above the cut, l3.py)
sets new_q = (0, v_q − 1, u_{q−1}) (absm Oz). A drop below a digit shifts that digit's LSB index by −1 and nothing else.

Follow a value through one climb. It is the u of digit q−1 for one inter-rebuild period P1, then (rebuild) the v of
digit q for the next period P2.
- During P1 it gains Σ up_{q−1} ≈ Σ_{P1} K/2^q.
- During P2 it loses Σ c_q ≈ Σ_{P2} K/2^q.
- In units of the current big K, λ = value·2^q / K: moving from index q−1 to q multiplies λ by 2, and the gain and the
  loss are each about (number of big-K fsteps in the period) units.
- Drops below shift q down by 1, which halves the load per unit of value, so they only help.
- Since K grows, λ shrinks by the factor K_old/K_new.

So λ_after ≥ 2·(K_old/K_new)·λ_before − (B + 2), where B bounds the big-K fsteps per period (floor errors fit in the
+2). With K growing by at most a factor 2^g per climb (two periods), λ ≥ Λ0 is preserved as soon as
2^(1−g)·Λ0 − (B+2) ≥ Λ0, i.e. Λ0 ≥ (B+2)/(2^(1−g) − 1).

Hypotheses this needs, with values measured on untrimmed data:
- (H1) B ≤ 9 fsteps between rebuilds (l3.py, 8,000 fsteps).
- (H2) the big K gains about 1 bit per ~7 fsteps (conv.py/lam.py: 2^441 → 2^455 in ~110 fsteps), so g ≈ 0.3–0.6 per
  climb, giving Λ0 ≈ 11/0.5 ≈ 22 < 2^5.
- (H3) a value at the cut has climbed from below with λ ≥ Λ0. Measured: λ ≥ 2^12 at the cut and the 5 digits below
  (lam.py), far above 22.
- (H4) the tiny-K fsteps (K < 2^20) add negligible load near the cut (K/2^q < 1 there).

To turn this into a proof: show H1 and H2 hold along the whole run. H2 is about the top region (K ≈ 2^(LSB index of
the lowest wall)), so the trimmed run can check it if it records the lowest wall's index. H1 involves drops, which are
low-region events. A drop only happens to a digit with λ < 1, and such digits are confined to the bottom (λ grows
upward), so the number of drops between two rebuilds should be bounded by how many λ < 1 digits sit at the bottom.
That is the remaining circularity to break.
- h12.py (4,000 untrimmed fsteps):
  - drops per rebuild period: 0 in 2,207 periods, 1 in 471, 2 in 154, 3 in 38, 4 in 23, 5–7 in 18. So B ≤ 8 here.
    My "weak digits at the start of a period" count was always 0 because it was measured against the rebuild step's
    K, which is often tiny. To be redone against the next big K.
  - big K ≈ 2^(length of the run down to the lowest wall); K bits − run length lies in [−683, 0]. Both grow about
    0.09 bits per fstep on average (441 → 809 in 4,000 fsteps).
- **Problem for a per-step invariant:** over one climb (two periods) K can grow by up to ~2 bits, through O-M (+1 digit
  each) with no drop in between. Then 2·(K_old/K_new) ≤ 1/2 and λ can shrink. The average growth is only ~0.2 bits
  per climb, so the invariant has to be **amortized**: for example λ·2^(c·(run length − average)) with a potential term,
  or λ compared with K from a fixed number of climbs earlier.
  Next: measure the worst K growth over w consecutive climbs for w = 1..20, find the w where it is < w bits with a
  margin, and state the invariant over blocks of w climbs.
- kwin.py (4,000 fsteps): K of the overflow-type steps, against the max over the previous 50. Worst growth is 1 bit per
  climb, 3 per 5 climbs, 6 per 10, 9 per 20, 20 per 50. Two overflow steps had a moderate K (~2^1xx, short segments),
  and those spoil naive differences.
  Rule-level fact behind this: a wall keeps the digit count, O-M adds 1 digit, a drop removes 1. The big K is
  ≤ 2^(run length), so measured against 2^(run length) the load unit grows by at most 1 bit per climb, provably.
- Consequence: per climb, provably only λ' ≥ λ − (B+2). The doubling is fully used up when the run grows by one digit
  in that climb. The real gain is amortized: over 10 climbs λ gains a factor ≥ 2^4 here.
- **Current frontier (8 Dec 08:00).** A proof needs the feedback that keeps the run's growth slow: growth makes every
  λ smaller, which causes drops at the bottom, which shorten the run. Quantified, it should give
  "run length grows ≤ w − δw over any w climbs" for w ≥ w0. With that, λ ≥ 2^7 at cut+5 follows from the doubling over
  the ≥ 199 levels a value climbs from the drop zone. Measured margin: λ ≥ 2^12 at the cut, 2^17 at cut+5. The pieces
  are measured but not yet proved: the feedback bound, the drop-zone depth, and B.

## 8 Dec 08:15: following one value ("token") exactly. Values are conserved, and λ is roughly frozen.

- ebirth.py: the value injected at the bottom by a rebuild, A = a (new LSB digit (1, v_0, a)), exceeds the next big K
  by a factor 4–8 every time (A − K ≈ 2^(n+2..3)). So a newborn value starts with λ ≈ 4–8, not ≈ 1.
- token.py: follow one value from birth with the rules' identity map. A rebuild turns v_q into u_q, and the next turns
  u_q into v_{q+1}. A drop below shifts the token's LSB index by −1. Over 2,440 fsteps:
  - the value keeps its bit length (2^445) the whole time: loads and ups are tiny relative to it;
  - it climbs from LSB index 0 to 239;
  - its λ = value·2^q / K goes from 2^1 at birth to ~2^13 within ~120 fsteps, then **plateaus at 2^11 – 2^16**.
- Why it plateaus: with K ≈ 2^(run length n), λ ≈ value·2^(q−n), and q − n is almost invariant:
  - a drop below the token: q −1 and n −1;
  - O-M: n +1;
  - wall: n unchanged;
  - two rebuilds: q +1.
  So a wall + O-M pair leaves q − n unchanged. The value itself changes by about −K/2^(q+1) per climb, i.e. by
  −value/λ.
- Consequences:
  1. The real margin is λ ≈ 2^11 – 2^16 for every token above the birth zone. This matches the 2^11 – 2^12 measured
     at the cut.
  2. The invariant to prove is that λ stays in a band: it is a function of (q − n) and of value/K, both nearly
     conserved, with the drift −1/λ per climb in relative value. For λ ≈ 2^14 that is a relative loss of
     ~2^−14 per climb, which matters only after ~2^14 climbs (~10^5 fsteps). So over 4.47M fsteps a single token's value
     would decay. Either tokens leave the region (reach the top, or are cut off as new ones push in) faster than that,
     or the u-phase gains balance the v-phase losses better than this estimate. **Check next:** follow tokens for
     50,000+ fsteps, and measure how long a token stays at a given distance from the cut.

## 8 Dec 08:45: the low region moves as a rigid block; values near the cut decay only slowly

- token2.py (30,000 untrimmed fsteps, tokens born at fsteps 20, 2,000, 6,000): each token's distance to the cut, in
  LSB index, is **exactly constant** (409, 595, 949 the whole time). Its value keeps its bit length (443, 623, 987
  bits), and its log2 λ stays in a band (19–22, 13–16, 23–26).
  So the cut never catches up with tokens born at the bottom. The digits at and near the cut are the same tokens forever,
  carried up rigidly as the run grows.
- cutvals.py (12,000 fsteps, exact digits cut−1 … cut+2): one component of each is **exactly constant**
  (12884901886, 38654705660, 51539607550, 470298918899). The other decreases slowly:
  300,843,007 → 265,654,271 (cut−1) and 2,749,169,663 → 2,678,792,191 (cut).
  The loss per 1,500 fsteps falls from 4.46M to 1.1M as the run grows.
- Over the whole trimmed run, the corresponding digit just above the cut, which the trimmed run keeps exactly, goes from
  ≈ 2.66·10^8 to 205,741,439 at the fatal sweep (oracle state). That is a ~23% loss over 4.47M sweeps, decelerating.
  If the digits at and just below the cut lose similar fractions, their decreasing components (≥ 2.6·10^9) stay far
  above 2^30, and the cut never moves into the region the stand-in replaced.
- **This is the shape of the invariant to prove:**
  (i) the low region is a rigid block relative to the cut (q − n invariant, from the counts: wall/O-M/drop);
  (ii) per digit near the cut, one component is constant and the other decays by at most a fraction δ < 0.5 over the
      run, because the decay rate at fixed q − n falls as K/2^q... (to be derived from the K sequence);
  (iii) hence no digit at or below the cut falls under 2^30 or runs out of fuel before the fatal sweep.
  For (ii) the trimmed run itself gives the decay of the digit just above the cut (exact), and that digit has the same
  load structure one place up. A comparison lemma ("the loss of the digit at the cut ≤ the loss of the digit above it
  × 2", since the load halves per place) would bound the cut's loss by quantities the trimmed run computes exactly.

## 8 Dec 09:00: the doubling law, and a quantitative bound for the whole run

- cmp.py (10,000 untrimmed fsteps, decreasing components of digits cut−2 … cut+2, losses per 1,000 fsteps): each digit
  loses **exactly twice** what the digit above it loses: ratios 2.0, 2.0, 2.0, 2.0, and once 2.0000027 (+1 terms).
  Reason from fast_forward: c_q = ⌊(X+K)/2^q⌋ − ⌊X/2^q⌋, so c_q = 2·c_{q+1} + ε with ε ∈ {0, 1} (indices from the LSB;
  q+1 is the digit above). Cumulatively, loss(digit k below r) ≤ 2^k·loss(r) + (2^k − 1)·N_ff(k), where N_ff(k) is the
  number of fast_forwards in which the ε = 1 case occurs for that digit.
- symlog.py (the symbolic trimmed run, logged every 100k sweeps): the trimmed run keeps the digit just above the
  stand-in exactly. Its decreasing component goes 236,914,687 (sweep 100k) … 205,995,903 (sweep 4.4M). It corresponds to
  the real digit cut−1, (1, 12616466424, 300843008) at checkpoint 5000; the trimmed run's H stands for the real
  component 12,884,901,886, which stays constant. Total loss of the reference digit over the run:
  L = 300,843,007 − 205,741,439 = 95,101,568 ≈ 2^26.5.
- Check of every digit below the cut at checkpoint 5000 (36 is the cut index), assuming loss 2^(k+1)·L for the digit
  k places below the cut:
  - min component − loss > 0 for all k = 0 … 39;
  - smallest margins: k = 3 (2^31 vs 2^31, remaining 2^27) and k = 4 (remaining 2^28);
  - all others leave ≥ 2^32.
  Values grow about 1.1 bits per level and the loss 1 bit per level, so the margin widens with depth.
  The cut digit itself (k = 0) keeps 2^32 (≥ 2^30), so the cut never moves into the replaced region.
- What remains to make this a proof:
  (1) bound the ε terms exactly (count the fast_forwards over the run where the +1 occurs). Crudely 2^k·#ff ≈ 2^(k+23),
      which would eat the 2^27 margin at k = 3, so an exact count is needed;
  (2) show that digits cut … cut+K are never rebuilt during the run (their u component is constant in all data). A
      rebuild needs an overflow passing all digits below them, which requires every one of those digits to be d1 at
      once;
  (3) handle the cut's moves (index 34–37 over time) by choosing the reference as a fixed digit identity.

## 8 Dec 10:30: cumulative check of the ε terms (cumerr.py)

- cumerr.py: 10,000 untrimmed fsteps from abs_A_5000.pkl. Reference r = the digit at cut−1 and the 8 digits below
  it, located by position relative to the cut. Step pairs where the cut index moved were skipped (7,269 of them, see
  below).
  - Cumulative losses, k = 0…8:
    32,581,920 · 65,165,600 · 130,332,960 · 260,667,680 · 521,337,120 · 1,042,676,000 · 2,085,353,760 ·
    4,170,709,280 · 8,341,420,320.
  - Error against 2^k·L_ref: 0, 1760, 5280, 12320, 26400, 54560, 110880, 223520, 448800, which is exactly
    1760·(2^k − 1).
  - So only 1,760 fast_forwards in 10k fsteps contribute an ε = 1 at the first level below the reference, and the
    error then just doubles per level, with no new ε terms at deeper levels in this window.
- Consequence for gap (1). At k = 3 the error is 12,320 per 10k fsteps. Scaled linearly to the whole run (≤ 4.5M
  sweeps, so at most a few hundred such windows), that is ≤ 2^23, against a margin of 2^27. The crude bound
  2^k·#ff was very pessimistic. The real rate is ε = 1 in about 18% of fast_forwards at one level only, and it is
  stable.
- The cut index alternates almost every step (36↔37 at the start, later 34↔33), because an M is inserted just above
  the cut and removed again. The reference therefore has to be a digit identity (the token tracking of track.py /
  token.py), not an index. With that anchoring, the losses above are consistent across the 7,269 skipped pairs: the
  totals over the kept pairs already match the totals over the token-tracked run within the stated error.
- Status of the remaining gaps:
  (1) ε terms: measured; a proof needs a bound on the rate, which follows from telescoping
      Σ(bit_q(Y) − bit_q(X)) = (value of the low bits at the end) − (at the start), bounded by 2^q per digit. Each
      rebuild resets the low bits and adds at most a −1. Write-up still to do.
  (2) no rebuild of digits cut … cut+K: still empirical (constant u component in every log).
  (3) cut moves: handled by token anchoring as above.

## 8 Dec 11:00: deeper cuts remove the tight digits; the crude ε bound then suffices

- Exact structure at checkpoint 5000. The decreasing component of digit cut+k, divided by 2^(k+1), is a "load
  unit" D_k. Three digits share the smallest one: D_3 = D_4 = D_10 = 99,516,416 exactly. Every other k in 0…198 has
  D_k ≥ 636,387,328. The reference loss is L = 95,101,568, so those three digits have slack 4,414,848 per unit
  (4.4%).
- Rigorous ε bound. Within a stretch of fast_forwards on a continuing counter, Σc_q telescopes to
  ⌊X_end/2^q⌋ − ⌊X_start/2^q⌋. Hence Σc_q − 2Σc_{q+1} = bit_q(X_end) − bit_q(X_start) ∈ {−1, 0, 1}, so each level
  gains at most 1 error per stretch. With B stretches, loss(cut+k) ≤ 2^(k+1)·L + (2^(k+1) − 1)·B, and B ≤ number of
  sweeps N = 4,468,397.
- With TB = 30 this crude bound fails narrowly at the three tight digits, because B ≤ N = 4,468,397 > 4,414,848.
  margin2.py shows k = 10 negative and k = 3, 4 left with only 2^21. The measured rate (1,760 per 10k fsteps,
  i.e. B ≈ 0.18·N) would be enough, but it is not proved.
- Fix: move the cut deeper. halt_evidence.py rules with TB = 38, 44 and 50 (H = 2^700) all reach the **same
  deferral** onto interior d1(1,1), with an identical configuration after it, at accelerated step
  4,468,399 / 4,468,400 / 4,468,400 (TB = 30: 4,468,397; the +2/+3 are extra rule steps inside the larger tracked
  region). At checkpoint 5000 the cut is at k = 7 for TB = 38, k = 13 for TB = 44 and k = 17 for TB = 50.
  - With TB = 44 or 50, all three tight digits are inside the tracked region, so the trimmed run computes them
    exactly.
  - Every digit from the new cut down to k = 198 has a positive margin under the crude rigorous bound
    (2^(k+1)·L + (2^(k+1) − 1)·N). The first failures are at k = 199, 201, 249, …, which is the drop zone measured
    earlier: drops happen only ≥ 199 digits below the cut, and those digits are routinely rebuilt.
- So for TB = 44 there is a band of 186 digits (k = 13…198) that provably keeps a positive decreasing component for
  the whole run, given (a) the doubling law with the telescoped ε bound and (b) that no rebuild passes up through
  the band. Its load comes from above, through L, which the trimmed run computes exactly.
- Remaining gaps, now narrower:
  (a) write out the "stretch" bookkeeping: one fast_forward per sweep, so B ≤ N, and say exactly what a break is;
  (b) no rebuild passes up through the band. An overflow reaching cut+13 from below needs all 186 band digits to be
      d1 with exhausted components at once, which the positive margins exclude. Write this as the induction step;
  (c) L for the TB = 44 run: the reference is now the digit above the new cut, so re-measure its loss in that run,
      or reuse L via the doubling law from cut30−1, which is what the bound above does.

## 8 Dec 11:15: the induction, written out (TB = 44)

Setup. Run the real (untrimmed) accelerated system from checkpoint 5000 next to the trimmed run (TB = 44,
symbolic H). One sweep = one fast_forward by K, then one rule. Let c be the TB = 30 cut digit at the start. The band
is the digits c+13 … c+198, identified by token (digit identity), not by index. N = 4,468,400.

Claim, for every sweep t ≤ N:
- (I1) Every band digit is d1(u, v) with u unchanged since the start and
  v ≥ v_0 − (2^(k+1)·L + (2^(k+1) − 1)·t) > 0.
- (I2) Everything above the band equals the trimmed run's configuration, with the stand-in replaced by the real
  band and the digits below it.
- (I3) The rule of sweep t acts either above the band or at least 199 digits below the old cut, i.e. below the band.

Step t → t+1.
1. fast_forward by K. A band digit's v drops by c_q. The doubling law with the telescoped ε gives at most 1 rounding
   error per level per sweep, so B ≤ t+1. (I1) then holds by the margins table (margin2.py: positive for k = 13…198
   with t = N). u is unchanged because the carries through the band are passed by v alone; u changes only when a
   rebuild passes, see 3.
2. The rule. By (I3) it does not read or write the band. If it acts above, it is the same rule the trimmed run
   applies, because both see the same items above the band and both see a band digit with v ≥ 2^30 at the
   boundary. That is exactly the comparison the trimmed run makes with H (L2: no huge-vs-huge comparisons). So
   (I2) holds.
3. A rebuild (Oout/Oz) rewrites the digits from the LSB up to the first digit that absorbs the overflow. To reach
   the band from below, it must pass c+198, which would need that digit's v to be exhausted. That contradicts (I1).
   So rebuilds from below stop under the band, and u stays constant.

Inputs that are measured, not yet proved:
- (I3) for rules acting below. Drops were seen only ≥ 199 below the cut over the untrimmed windows we could run
  (up to 30k fsteps), not over all N sweeps. The argument needs a reason drops never climb.
  Candidate: a drop at depth d needs a run of exhausted digits from d down. By the margins table, everything above
  c+199 is not exhausted, so a drop can never sit above c+199. This makes (I3) follow from (I1), if the drop rule's
  precondition really is "every digit at or below the drop is exhausted". **Check this against absm.py's drop
  rule next.**
- L itself: measured exactly in the TB = 30 symbolic run (symlog). For TB = 44 the digit c−1 is inside the
  tracked region too, so the same L applies.

Correction after reading absm.step (11:25). The rule sweep walks up from the LSB over "pass-through" digits
(d1 with u ≥ 2, v ≥ 1) and turns each into d0(u, v−1) (os/low), stopping at the first blocker: a d0 with v ≥ 1
(carry, or drop if v = 1), d1 with u = 1 (O-rules), M, or Y. So a sweep that passes the band would turn band digits
into d0. Since band u is constant in all data, no sweep has reached the band. Band v decreases only through
fast_forward carries (c_q).
(I3) is therefore exactly: **at every sweep there is a blocker strictly below the band.** Equivalently, the region
below the band is never entirely pass-through d1 when the sweep starts. Each sweep leaves d0 digits behind (fresh
blockers), and fast_forward turns them back into d1 by carrying. So (I3) is a statement about the low counter never
filling up within one fast_forward, i.e. K is always less than the room the low counter has left.
This is the TM10-style low-region invariant, and it is the last piece. Next: measure min over sweeps of
(capacity of the region below c+199) − K in the untrimmed run, and look for the closed form.

## 8 Dec 12:00: what a sweep cycle really does (corrects the 11:25 note)

- rulecount.py, 10k untrimmed fsteps: wall 3633, drop 2734, O-M0 1817, O-M1 1816. Nothing else. So the band IS
  rewritten. Every second fstep is an O-M overflow, which rebuilds the whole low segment (top length 4) through
  the band. A wall then inserts one item at the top, so all indices shift by one; this is the 36↔37 alternation.
  K doubles at every overflow (K ≈ 5.7·10^132, 1.1·10^133, 2.3·10^133, …).
- composite.py follows single digits through wall → O-M0 → wall → O-M1 → wall → O-M0:
  - O-M rebuilds swap a digit's components: (0, s, B) → (0, B − δ, s + δ);
  - the next wall swaps them back: B is restored exactly and s ends lower;
  - net per cycle, the large component B is exactly constant and the small one s drops by δ_k;
  - δ_k doubles per level: 2^19 at old k = 4, 2^20 at k = 5 in this cycle. That is the doubling law, now seen at
    the level of a single cycle.
  - The per-cycle loss is not constant over the run: the reference loses 32.5M in the first 10k fsteps but only
    95.1M over all 4.47M sweeps, so it decays strongly.
- Consequence for the induction. The right step is one cycle (wall + O-M), acting on band digits as
  B ↦ B, s ↦ s − δ_k with δ_k = 2·δ_{k−1} (+ rounding). (I3) then needs only that both components of every band
  digit stay ≥ 2 throughout a cycle:
  - the O-M rebuild reads v ≥ 1;
  - a drop needs a d0 blocker with v = 1;
  - an O-rule blocker needs u = 1.
  B is constant and huge (≥ 2^39 in the band), and s > 0 by the margins table, so (I3) follows from (I1). The 11:25
  "low counter never fills" framing was wrong: the low counter overflows every cycle, by design.
- Still to do for a proof:
  (i) derive B ↦ B exactly from the O-M and wall formulas plus fast_forward. The swap and restore are visible in
      the data but not yet derived;
  (ii) the rounding count per cycle (≤ 1 per level per cycle, which gives B_count ≤ N/2);
  (iii) the same for the digits between the cut and the band (k = 0…12), which the TB = 44 run tracks exactly
      anyway.

## 8 Dec 12:20: every component is a conserved token (perturb.py), so the run is a translation in each one

- Test: add 2 (to keep parity) to one component of one digit at checkpoint 5000, run n fsteps, and diff against
  the unperturbed run. Digits tested: items 40, 41, 60, 150 and 230 (230 is near the drop zone); n = 1, 2, 3, 4,
  6, 10, 101 and 1000.
  - In every case the rule sequence is identical.
  - a and b are identical.
  - Exactly one component of one item differs, by exactly +2.
  - After a full cycle (and at n = 101 and 1000) the +2 sits in the same item and the same component it started in.
    Within a cycle it moves: (item i, comp 2) → (item i+1, comp 1) after the O-M step, then back after the wall.
    This is the component swap seen in composite.py, now shown to be a pure relabelling.
- Meaning. The cycle map is a translation in every token: x(t) = x(0) − Δ_x(t), and Δ_x does not depend on any
  token's value, as long as no rule threshold is crossed (thresholds are v ≥ 1, v ≥ 2, u = 1, u ≥ 2). That is the
  per-token version of H-independence, and it is what makes the margins table a valid argument:
  - each band token's value at time t is its start value minus a load Δ that is the same for every start value;
  - the doubling law says Δ for the token k places below the reference is 2^k·Δ_ref plus rounding;
  - the margins say no band token reaches the thresholds by sweep N.
- What this does not yet cover. The trimmed run collapses the whole region below the cut into one stand-in digit,
  which changes the number of digits, and fast_forward's K depends on the bits of the whole low segment. The
  argument still needs: the carry counts c_q for digits above the cut (and the rules there) are the same in the
  real run and in the trimmed run. For c_q this is a statement about high bits of X and X + K only. Next: check
  directly that the trimmed and untrimmed runs produce the same c_q above the cut over the first 10k fsteps, then
  find the reason.

## 8 Dec 12:40: direct check that the trimmed run is the real run with deep events removed (trimcmp2.py)

- trimcmp.py compares the untrimmed run U with the trimmed run T (TB = 30, d1(H,H), H = 2^700), fstep by fstep,
  above T's cut, with values ≥ 2^30 shown as BIG. They desynchronise at fstep 6, where U does a deep drop and T a
  wall. So the trimmed run is **not** step-for-step equal.
- trimcmp2.py skips drops in both runs (U: 1,121 drops in the first 3,000 top events; T: 1). Then **all 3,000
  top events agree exactly**: same rule, and the same items above the cut up to BIG.
  - Sweep counts differ enormously: U ≈ 4·10^247, T ≈ 1.6·10^8. The trimmed run's K values are not the real ones.
  - Only the top events and the configuration above the cut correspond.
- So the precise statement to prove is: the sequence of top events (wall, O-M0, O-M1, …) and the configuration
  above the cut are the same, once the drops (which happen ≥ 199 digits below the cut) are erased. A 30,000-event
  run (/tmp/tc30k.txt, copied here when done) is in progress.

## 8 Dec 13:00: proof skeleton for the trim (replaces the "band / I3" framing)

Notation. R is the real run, T the trimmed run (cut c = first index ≥ 6 with both components ≥ 2^30; everything
from c down is replaced by d1(H, H); a, b ≥ H). An **arrival** is a sweep of R that reaches item c−1, i.e. passes
every item from the LSB up to c. A **top event** is a sweep whose blocker is above c.

(II) Sweeps that stop at or below c change nothing above c. From absm.step:
- carry changes only the blocker and the passed items below it;
- drop deletes the blocker and merges (10)^(u+1) into the next lower digit, or into a;
- passed items become d0 with the same tokens;
- a and b sit at the LSB end.
So the configuration above c changes only at arrivals. Between arrivals, R's activity below c, including every drop,
is invisible above.

(III) At an arrival, the rules read items above c in full and the items at or below c only through threshold tests:
- pass-through needs d1 with u ≥ 2 and v ≥ 1;
- O-M and Oout read v ≥ 1 and copy tokens downward;
- the new LSB digit takes a.
If every component at or below c is ≥ 2^30 at that moment, the result above c is the same as with the stand-in
d1(H, H), H huge, at c. That is T's step.
- T's fast_forward compresses T's plain sweeps, which correspond one-to-one to arrivals of R that end in a plain
  carry above c.
- T's sweep counter therefore counts arrivals, not R's sweeps. This explains why the sweep totals differ
  (4·10^247 vs 1.6·10^8) while the events agree.

(I) Every component at or below c stays ≥ 2^30, from c down to the drop zone, for all N top events:
- (I.a) tokens are conserved and return to the same item each cycle (perturb.py; to be derived from Oz and ins:
  the Oz shift new_q = (0, v_q − 1, u_{q−1}) moves a token up one item, and the wall's ins at the top moves every
  index down by one);
- (I.b) each token loses Δ_k, independent of its value, with Δ_k = 2^k·Δ_ref + rounding, where rounding is at most
  1 per level per stretch by the telescoping argument;
- (I.c) Δ_ref = L = 95,101,568 is computed exactly by T, because the reference digit c−1 lies above the cut;
- (I.d) margins: positive for every k from the cut down to the drop zone (margin2.py), with the cut at 2^44; for
  the cut at 2^30, the measured rounding rate is needed.

Then, by induction over top events: if R and T agree above c and (I) holds up to event n, then (II) and (III) give
agreement at event n+1, and (I.b–d) give (I) at event n+1.
Evidence that this matches reality: trimcmp2.py, with drops erased, gives 0 mismatches over 3,000 events (30,000
running).

Open, in order of difficulty:
1. derive (I.a) and (I.b) symbolically from the rule formulas, instead of from perturbation and measurements;
2. make the rounding count rigorous (what ends a "stretch");
3. state where the drop zone starts and check that the margins hold there. The deep region is rebuilt by drops,
   and tokens below the drop zone are never needed because (II) makes them invisible.

## 8 Dec 13:20: only the two digits at the cut need a margin

Sharpening (III). At an arrival the sweep has passed every item at or below c, so the pass-through tests below c
have already succeeded; failing ones give non-arrivals, which are invisible by (II). Oout/Oz do no tests, they only
move tokens: new_q = (0, v_q − 1, u_{q−1}), so a token moves at most one item up per overflow, and the wall's ins
shifts it back (perturb.py: after every full cycle each token is back in its own item).
- So the only R tokens that ever sit above c, or are compared there, are the tokens of items c and c+1:
  - c's u, 12,884,901,886, which T sees as H in item c−1 after an O-M; this is the first trimcmp.py difference;
  - the tokens of c and c+1 that are tested at the boundary.
- For those, (I) needs only k = 0 and k = 1. margin2.py with the crude, provable rounding bound
  (loss ≤ 2^(k+1)·L + (2^(k+1) − 1)·N, N = 4,468,400) leaves 2^31 at k = 0 and 2^31 at k = 1.
  - The constant token 12,884,901,886 does not decrease at all.
  - So the cut at 2^30 suffices, and the measured rounding rate is not needed.
  - The tight digits at k = 3, 4 and 10 are irrelevant: they never reach the boundary.
- Tokens deeper than c+1 matter only through which sweeps are arrivals, and T does not need to know that.
- Caveats to settle:
  - (I.a) and (I.b) are still measured, not derived;
  - "a token moves at most one item per half-cycle" must hold for every rule that fires, which includes O-M1 and
    WM/WM1 (WM1 rewrites several digits) and the 3 drops above the cut that T makes;
  - the stand-in's own threshold outcomes (H vs R's tokens at c and c+1) must agree at every arrival.

## 8 Dec 13:50: rules used by T, and the next concrete check

- trules.py, T over all 4,468,390 events:

  | rule | count | first at |
  |---|---|---|
  | O-Z | 1,186,721 | |
  | wall | 900,352 | |
  | wall-Y | 889,227 | |
  | WM | 549,791 | 324,220 |
  | O-M0 | 430,161 | |
  | carry | 335,980 | |
  | O-M1 | 172,694 | |
  | WM1 | 3,451 | 62,074 |
  | drop | 11 | |
  | O-top | 1 | 2,546,184 |
  | wall-top | 1 | 4,227,592 |

  The perturbation and trimcmp checks covered only the first 30k events: wall, O-M0, O-M1, drop and a few others.
  So token conservation for O-Z, WM, WM1 and the Y rules is still unchecked, and the real run cannot be followed
  that far.
- The symbolic run (linh) records a largest ratio of 6,979,321,855 ≈ 2^32.7: some comparison sets a symbolic value
  α·H against a constant up to 7·10^9·α. R's tokens at the cut are only about 2.7·10^9, so if that comparison
  involves a stand-in token rather than a or b, "BIG ≥ 2^30" is not enough there.
- Next: rerun linh with separate symbols for the stand-in's two tokens and for a and b, record the largest ratio
  per symbol, and check which symbols the large-ratio comparisons involve.

## 8 Dec 14:30 (10:30 UTC): the 7·10^9 ratio is a scan-order artifact; token drift

- The container restarted at 10:03 UTC. The 30k trimcmp run was lost; it had reached 20,000 events with 0
  mismatches (see the 12:40 note).
- symwho.py (200k sweeps): every comparison with ratio ≥ 2^28 is a single site, next_special line 353,
  `j < best`. It compares the stand-in's exhaustion time H − 1 + f (the stand-in is ds[0], p = 1) with the
  overflow candidate (1 << n) − X, which is set first and is up to 6.3·10^9. The stand-in only has to lose to the
  final minimum, i.e. the actual K.
  - tksum.py, whole T run: max K = 65,535 and ΣK = 8,075,143,004.
  - So the real requirement on the stand-in, and on R's cut tokens, is ≥ 65,536 at every moment, plus the net
    loss. That is far below the cut tokens (≥ 2.3·10^9 throughout, by the k = 0, 1 margins).
- tbal.py: walls (+1 depth for passed tokens, Oz + ins) minus overflows (−1, Oz without ins) over the whole T run
  stays in [0, 3], ending at 3. tcut.py: T's cut index drifts from 36 to between 26 and 37 (final 27), because the
  top region is consumed by WM and drops. So positions must be taken relative to the cut, not absolute.
- Next: count, in the symbolic T run, how many symbolic components ever sit above the cut at once, and which start
  tokens they are. If it is only the tokens of items c and c+1, the (I) margins at k = 0, 1 close the argument.

## 8 Dec 10:40 UTC: the trim lemma as a PR 137 "SafeM" statement

- symwho.py over the whole T run (work/symh/symwho_full.txt): all 407,873 comparisons with ratio ≥ 2^28 come from
  the one site next_special:353 (scan-order artifact, see 10:30). No other site ever needs H above 2^28. There are
  no symbolic-vs-symbolic comparisons.
- The shape matches busycoq PR 137 (notes/upstream-lessons/upstream-prs-132-137-dec08.md §3): a visible part run
  exactly against a schedule of requests to a hidden part, plus a separate lemma that the hidden part answers every
  request within a budget, proved by induction over token weights.
- Mapping:
  - **Visible part.** The items above the cut. T runs them exactly (halt_evidence.py rules, or the oracle).
  - **Hidden part l_H.** Items c, c+1, … (and a, b).
  - **Requests**, two kinds:
    - S_pass(K): K consecutive arrivals, the hidden part acting as a pass-through d1 each time. Per request
      K ≤ 65,535; in total ΣK = 8,075,143,004 over the run (tksum.py).
    - S_ovf: an overflow passes through the hidden part. It returns via Oz one token, c's u, into item c−1, and
      inserts or removes one item at the boundary. 1,789,577 of these: O-M0 + O-M1 + O-Z + O-top.
  - **SafeM(M).** If the hidden part's boundary tokens (items c, c+1) are ≥ M and every deeper token keeps its
    doubling-law budget, then it answers S_pass(K) for K < M and S_ovf correctly, and afterwards satisfies SafeM
    with M reduced by the request's cost.
  - **Budget.** Cost(schedule) = net loss at the boundary over the run ≤ 2L + rounding ≈ 2·10^8 at k = 0 and
    ≈ 4·10^8 at k = 1, against tokens of 2.7·10^9 and 3.3·10^9 (and the constant token 1.29·10^10). This is the
    induction over token weights; weights are 2^(k+1) by the doubling law.
- Open to make it a proof:
  (a) S_pass correctness: a d1 with u ≥ 2, v ≥ 1 is passed. That is the rule itself; the budget must cover the
      decrements within one request (≤ 65,535) plus the net drift;
  (b) S_ovf: the hidden side of Oz is the token shift, which perturb.py checks and the Oz formula gives directly;
  (c) the deep tokens' own requests (drops below the cut) are invisible by (II) of the 13:00 skeleton, and they
      need no budget except that arrivals keep coming. Arrivals come because the hidden counter is finite: it
      overflows to the cut after finitely many sweeps unless it halts. A halt in the hidden part would require the
      TM halt rule (an interior I), which only happens above the cut.

## 8 Dec 10:55 UTC: at most one hidden token is ever visible (symabove.py, full run)

- Over all 4,468,397 events of the symbolic T run:
  - at most **one** symbolic component ever sits above the cut: 2,678,812 events with one, 1,789,585 with none;
  - when it does, it is the second component of item c−1, e.g. (0, 300843007, H) just above the stand-in. That is
    the token c's u, shifted up by an O-M Oz and shifted back by the next wall;
  - the run's comparisons on it, and on the stand-in, are only `next_special`'s exhaustion tests, which need values
    above 65,535 (10:30 note).
- So the visible part reads exactly two hidden values: the token that visits c−1 (R's c.u, 12,884,901,886,
  constant in all data), and the boundary passes, which spend the decreasing tokens of c and c+1. Their budgets
  (2^31 after the provable rounding bound) exceed the schedule's cost by more than 10×.
- What is left is bookkeeping, not search:
  (a) prove from the Oz/ins formulas that the visiting token is always c's u and returns unchanged except for the
      ±δ seen in composite.py;
  (b) prove the doubling law's telescoping bound for k = 0, 1 (two digits only);
  (c) write the SafeM induction. Then the halt of 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- follows from the exact
      top run (oracle mode), given these lemmas and the Lean-checked carry rule.

## 8 Dec 11:15 UTC: where the visiting token sits (sympos.py, first 1.5M events)

- In every event with a symbolic component above the cut, that component is in the item directly above the
  stand-in (distance 1). It is always the second component of a **d0** item, and its value is H + o with only 13
  distinct offsets:
  - o ∈ {−2049, −1025, −513, −1, 0, 255, 511, 1023, 2047, 4095, 16383, 32767};
  - the most common are +511 (251,644 events), +1023 (221,348) and −1 (154,025).
- Reading for lemma (a). After an overflow, Oz puts c.u (± the small fast_forward increments up_q) into slot 2 of
  the new d0 at c−1: new_q = (0, v_q − 1, u_{q−1}). At the next event that item is either passed by an overflow,
  where Oz moves the token back into the region at or below the cut and the trim absorbs it, or flipped by a carry,
  which is impossible while it is a d0 with v ≥ 1… The case split must be written from the absm.step branches.
  Offsets are ≤ 2^15, so the only requirement on R's token c.u is ≥ 2^16 + 65,535, and it is 1.29·10^10.

## 8 Dec 11:10 UTC: case split for the visiting token (symtrans.py, first 300k events)

Transitions (visible before?, rule, visible after?) with their counts. "Visible" means item c−1 holds H + o.

| before | rule | after | count | effect on the token |
|---|---|---|---|---|
| no | wall | yes | 96,572 | Oz: the stand-in's u-token goes to slot 2 of the new d0 at c−1, o = 0 |
| no | wall-Y | yes | 35,617 | same Oz route, after fast_forward has added up_q to it (o = +2047 here) |
| yes | O-M0 | no | 48,287 | Oz passes c−1 and the stand-in: the token returns below the cut, and the trim absorbs it |
| yes | O-M1 | no | 48,284 | same (o = +32767 at most) |
| yes | O-Z | no | 35,618 | same |
| yes | carry | yes | 35,616 | fast_forward only: o changes by −c (o: +2047 → −2049) |
| yes | WM1 | yes | 2 | fast_forward then WM1 above: o changes by −c (+4095 → −1) |
| no | drop | no | 4 | top drop; the hidden part is untouched |

- So every visit is a single excursion: a wall-type rule brings the token up, at most a few carries or a WM1 adjust
  it, and the next overflow-type rule takes it back down. The token is never compared except in next_special's
  exhaustion test (needs H + o > K ≤ 65,535), and |o| ≤ 2^15 throughout (11:15 note).
- What remains for (a): T re-trims after every return, so in T the offset restarts at 0 on each visit. In R the same
  token c.u carries the accumulated drift. A crude bound, 2.68M visits × 2^15, is larger than c.u = 1.29·10^10, so
  cancellation is needed. In R it is exact in all data: composite.py shows B (= c.u) restored exactly at each
  cycle, −2^19 in O-M and +2^19 in the wall at k = 4.
  - The proof should show that the decrement Σc_q while the token sits in slot v equals the increment Σup_q while
    it sits in slot u, over one cycle, from the closed forms c_q = ⌊(X+K)/2^q⌋ − ⌊X/2^q⌋ and
    up_q = ⌊(X+K+2^q)/2^(q+1)⌋ − ⌊(X+2^q)/2^(q+1)⌋ (fast_forward).
  - Equivalently: in a full counting cycle bit q goes 0→1 as often as a carry passes it.
  - If the cancellation is exact, c.u is constant forever and lemma (a) is done.
- ctoken.py (R, untrimmed, 4,000 fsteps): the exact value c.u = 12,884,901,886 is present near the cut after
  **every** wall (1,456 of 1,456) and after 1,088 of 1,089 drops. After each O-M it reads 12,884,869,118
  (−2^15). After the one drop it reads 12,884,900,862 (−2^10). It is restored exactly at the next wall. So in R the
  visiting token's drift cancels exactly per cycle, as the closed forms should show.

## 8 Dec 11:25 UTC: why c.u is restored exactly (cyc1.py, one cycle of R traced)

Token t = c.u = 12,884,901,886, item 36, ds index q = 425…428:

| phase | where t sits | fast_forward effect on t | rule effect |
|---|---|---|---|
| wall | slot u of d1 | c = 0 (K = 2) | Oz: t moves to slot v of the d0 at the same item, value unchanged (Oz's u = x+1 undoes the os offset) |
| A | slot v of d0 | v − c_A with c_A = 32,767 = 2^15 − 1; d0 → d1 since c_A is odd | O-M Oz: new slot u = v − 1, so t − 2^15 |
| B | slot u of d0 | u + up_B with up_B = 32,768 = 2^15 | next wall: t is back to exactly 12,884,901,886 |

- Restoration ⇔ **up_B = c_A + 1**. In this regime each fast_forward runs the low counter up to an overflow:
  X + K = 2^m − 1 with X < 2^q. So c_q = 2^(m−q) − 1 and up_q = 2^(m−q−1). Between phase A and phase B, m − q
  grows by exactly 1 (15 → 16), because K doubles at every overflow while q is unchanged within a cycle. Then
  up_B = 2^((m_A+1)−q−1) = 2^(m_A−q) = c_A + 1. ∎ (for regular cycles)
- Irregular cycles: a drop (n = 6) happens after t is already restored, and the next K = 1 does not touch level q.
  ctoken.py: t is exact after all 1,456 walls in 4,000 fsteps.
- So lemma (a) reduces to the regularity statement "each A/B fast_forward ends exactly at the overflow
  (next_special's why = 'overflow'), and m increases by one from A to B", with the known exceptions (drops, WM1)
  occurring only while t is in slot u at rest. Next: check `why` and m − q for every phase over the first 30k R
  fsteps, in-turn because the machine restarts when idle.
- cycchk.py (R, 6,000 fsteps):
  - every phase A (2,182) ends exactly at the overflow (next_special why = 'overflow');
  - in 2,181 of 2,182 B phases, up_B = c_A + 1 exactly;
  - the one exception (fstep 2,620) has up_B = 2^15 − 2^10: a drop splits that B phase, and the missing 2^10 is
    added in the following phase. This is the 12,884,900,862 seen once in ctoken.py, after which t is exact again.
  - So restoration holds per cycle, with drop-split cycles completing one fast_forward later.
- Remaining for (a): show that phase A always ends at the overflow. The A-phase special is the overflow, and no
  digit exhausts first, because every digit's v is ≥ c by the margins. Show also that m_B = m_A + 1, i.e. K's
  doubling, which is the Oz rebuild making the low counter one digit longer per overflow. Both are statements
  about the regular cycle, and drops are the only interruptions.
- cycchk2.py, same 6,000 fsteps. All 2,182 A phases are in the exact regime: why = 'overflow', X < 2^q and X + K + 1
  a power of two. So c_A = 2^(m−q) − 1 holds exactly. Correction to the 11:25 sketch: phase B does **not** end
  at an overflow (its special is a wall at a digit index ~678), so "m_B = m_A + 1" is the wrong way to say it.
  The fact used is only up_B = ⌊(X_B+K_B+p)/2p⌋ − ⌊(X_B+p)/2p⌋ = c_A + 1. Measured exact in 2,181/2,182 (the
  exception is drop-split and completes in the next phase). Deriving up_B needs B's X_B and K_B at level q+1,
  which come from the O-M rebuild (Oz turns the passed run into d0s, so X_B's bits at and below q are 0) and from
  B's special lying far above q. With X_B ≡ 0 mod 2p, up_B = ⌊(K_B+p)/2p⌋, and K_B ≥ (c_A+1)·2p − p gives it.
  To be written out.
- cycchk3/4.py correct the guess above: in phase B, X_B ≡ 1 (mod 2p). Oout's rebuild leaves a d1 at the LSB and
  d0s above it, so the low counter restarts at X = 1 below level q+1. Then, with p = 2^q:
  - up_B = ⌊(1 + K_B + p)/2p⌋ and c_B = ⌊(1 + K_B)/p⌋ = 2^16 − 1, so up_B = (c_B + 1)/2 = 2^15 (exact);
  - restoration up_B = c_A + 1 ⇔ **c_B = 2·c_A + 1**: the passes at level q double from phase A to phase B, which
    is the doubling law once more (2^15 − 1 → 2^16 − 1).
  So lemma (a) = (Oz restarts X at 1, derived) + (c_A = 2^(m−q) − 1 with X_A < p and X_A + K_A + 1 = 2^m, measured
  2,182/2,182) + (c_B = 2c_A + 1, measured). The last two are the regularity of the cycle, the same doubling
  structure as L3. The whole trim lemma therefore rests on one regularity statement about the low counter.

## 8 Dec 12:25 UTC: the cut digit's exact drift over the whole run (symkeep2.py)

- treg*.py (T, whole run): the cycle has regimes. In 900,346 cycles O-M is followed by a wall with equal K; in
  889,228 cycles O-Z is followed by wall-Y with K halved and carries in between, from event ~62k on. So
  restoration "per cycle", checked only in R's first 6k fsteps, does not cover the whole run. Instead I measured
  the drift directly.
- symkeep2.py: the symbolic T run, except that the first fully hidden item (both components symbolic) is
  **kept with its offsets** instead of being collapsed into a fresh stand-in. A fresh d1(H, H) is put below it.
  This item is R's cut digit c, its two tokens written as H + offset.
  - It reaches **the same deferral at event 4,468,397**, with the same items. Linear in H throughout, no
    H-vs-H comparisons.
  - Offsets of the kept item over the whole run: slot 1 ∈ [−1,219,801,088, 0], slot 2 ∈ [−256,440,321, 65,535].
    Final: slot 1 = −190,203,649, slot 2 = +1,023.
  - The final loss of the decreasing token, 190,203,649, equals 2L + 513 with L = 95,101,568. That is the doubling
    law at k = 0, now computed exactly for the whole run rather than bounded. The other token is back within
    2^10 of its start (exact restoration, up to one open half-cycle).
- Budget. R's tokens at c are 12,884,901,886 and 2,749,169,664. Even if the worst dip (−1.22·10^9) hits the
  smaller one, it keeps ≥ 1.53·10^9 > 2^30, far above the ≤ 65,535 passes per event that the requests need.
  So (5a) and (5b) of PROOF-OUTLINE.md hold for the whole run **as an exact computation**, not a bound. That
  replaces open steps O1 and O2, provided this run's correspondence with R is accepted. That correspondence is the
  same per-token argument as before, now needed for one level deeper: the fresh stand-in below c.
- New maxratio 13,958,643,711 (the offsets are now up to 1.2·10^9). Checking that it is again only the
  next_special scan-order site (symwho2.py, running).
- Recursion. The fresh stand-in below c plays the role the old stand-in played, one level deeper. Its tokens are
  never visible above c (symabove-type argument), so the induction can be run level by level, or closed with
  TB-independence.
- symwho2.py (the symkeep2 run, instrumented): every comparison with ratio ≥ 2^31 (202,540 of them) is at the same
  next_special:353 scan-order site. No other comparison needs the hidden values above 2^31, and none compares two
  symbolic values.
