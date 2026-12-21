# Proof outline: 1RB0LC_1RC0RC_1LD0RB_1LA0LE_1LD1LF_1LD--- halts (8 Dec 2026)

Status: **not a proof yet**. Every step below is either derived from the rule formulas or checked exactly on the data. The
open steps are marked. The details, with dates, are in LEMMA.md (from "8 Dec 13:00" on) and the scripts are in work/.

## Shape (busycoq PR 137 style)

1. **Visible run.** From sweep checkpoint 5000, the items above the cut (the first item at index ≥ 6 with both
   components ≥ 2^30) are run exactly: `halt_evidence.py rules` (abstract rules) or `oracle` (exact RLE simulation of
   the TM for every special sweep). The machine halts at event 4,468,398. This is the "schedule".
2. **Hidden part.** Everything from the cut down. In the trimmed run T it is the stand-in d1(H, H); in the real run R it
   is the actual tape. T's run is the same for every even H > 7·10^9 (linear-in-H symbolic run, no H-vs-H comparison).
3. **Requests.** The visible part asks the hidden part only:
   - to pass sweeps (T's fast_forward K ≤ 65,535 per event, ΣK = 8.08·10^9);
   - at an overflow, to lend one token (c.u) to the item just above the cut, and to take it back at the next overflow
     (symabove.py: never more than one hidden value visible; sympos.py: always slot 2 of a d0 one item above the
     cut, offset within 2^15).
4. **Invisibility of the rest (derived).** Sweeps of R that stop at or below the cut change nothing above it (carry,
   drop and the passed items, from absm.step). So R's deep drops are invisible, and erasing them gives T's event
   sequence. trimcmp2.py: 20,000 events, 0 mismatches.
5. **Budget (SafeM).** The hidden part answers every request correctly if, at every event:
   - (5a) the boundary items c, c+1 keep both components ≥ 2^16 + 65,535. The decreasing tokens start at 2.7·10^9
     and 3.3·10^9 and lose at most 2^(k+1)·L + (2^(k+1) − 1)·N (doubling law with the telescoped rounding bound,
     L = 95,101,568 computed exactly in T, N = 4,468,400). That leaves 2^31 each.
   - (5b) the lent token c.u = 12,884,901,886 comes back unchanged. Derived: a visit costs it c_A + 1 and gives back
     up_B. The Oz rebuild restarts X at 1, so up_B = (c_B + 1)/2, and restoration ⇔ c_B = 2c_A + 1.
     cycchk*.py: exact in 2,181 of 2,182 cycles; the drop-split one completes in the next phase.

## Update 8 Dec 12:45 UTC: (5a) and (5b) computed exactly

symkeep2.py keeps R's cut digit c as an explicit symbolic item (H + offset per token), with a fresh stand-in below it.
- It reaches the same halt event, and is linear in H throughout.
- The large comparisons are only the scan-order site (symwho2.py).
- The worst offset over the whole run is −1,219,801,088. R's tokens there are 2,749,169,664 and 12,884,901,886, so both
  stay above 1.5·10^9.
- The net loss is exactly 2L + 513.

So O1 and O2 below are no longer needed for the budget: it is computed, not bounded. What remains is O3 (the hidden part
is read only through the listed requests), now applied to the fresh stand-in one level below c. That is the same
argument one level deeper, and the TB-independence runs (2^30 to 2^50, same halt) are the data for it.

## Open steps (O1 and O2 superseded by the update above)

- (O1) **Cycle regularity.** In phase A the special is the overflow, with X_A < 2^q and X_A + K_A + 1 = 2^n, n − q = 15
  (or 14), so c_A = 2^(n−q) − 1. In phase B, c_B = 2c_A + 1; usually B's special is the d0(0, ·) at digit q + (n_A − q),
  which gives j = f + 2^(q+15). Measured on every cycle in 6,000 fsteps; not yet proved for all cycles. It holds as long
  as the region between the cut and the run top is rebuilt to d0s by each wall (a fact about the visible part, which T
  computes exactly).
- (O2) **The doubling law for k = 0, 1** as a written lemma: c_q = 2c_{q+1} + (bit_q(Y) − bit_q(X)), telescoped over a
  stretch, at most one rounding unit per level per event.
- (O3) Formal statement of "the visible part's step depends on the hidden part only through the requests in 3"
  (absm.step case split; L2 in LEMMA.md is the symbolic check of it).

With O1–O3 the halt follows from the exact visible run (oracle mode) plus the Lean-checked carry rule (`lean/Counter.lean`).

## O3: how the visible step reads the hidden part (case analysis of the code)

Setting. `ds` = the low counter segment, LSB first; the hidden part is ds[0 … h−1] (the fresh stand-in, and in R
everything below the kept cut digit). One accelerated event = `fast_forward(K)` then one `absm.step`, after
`normalize`.

1. **next_special** (counter.py:340). For each digit i it forms the candidate j_i = f_i + min(ms_i)·2^i, and it forms
   the overflow candidate 2^n − X.
   - Hidden digits enter only through their j_i. With v ≥ 2 and u ≥ 2 (true for every hidden token, by the budget),
     j_i ≥ 2^i·(v_i − 1) is larger than the winning candidate, because K ≤ 65,535 per event in T and the winner is
     the same in R by the event matching.
   - So hidden digits never win, and the only thing read from them is "not the minimum". These are exactly the
     comparisons symwho*.py logs at counter.py:353; all of them resolve the same way for every large value.
   - X's hidden bits enter K through f_i and 2^n − X, but only modulo 2^h for the digits above. In T the hidden
     counter is the stand-in's single bit, in R it is the real low counter; the visible digits see the same arrivals
     (point 4 of the shape).
2. **fast_forward** (counter.py:358). Each digit is updated from its own (k, u, v) and the closed forms c_i, up_i:
   the new bit is ((X + K) >> i) & 1, u + up_i, v − c_i. Visible digits depend on hidden ones only through
   X mod 2^i, which point 4 covers. a and b get arithmetic in K; T resets them to ≥ H, and they feed only the new
   LSB digit (Oout's A), which is hidden.
3. **absm.step branches** (absm.py). The sweep collects `os` over pass-through digits from the LSB (d1, u ≥ 2, v ≥ 1)
   and stops at the first blocker.
   - In every top event the hidden digits are all in `os`. Their test succeeded, and only their (u−1, v−1) are
     carried along.
   - **carry / drop**: the blocker is above the hidden part. The passed digits become (0, u, v−1) in place; no
     token moves.
   - **wall / wall-Y / wall-top / O-M0 / O-M1 / O-Z / O-top**: Oout(os, A) rebuilds the passed digits as
     new_0 = (1, v_0 + 1, A) and new_q = (0, v_q − 1, u_{q−1}). A hidden token moves at most one digit up. The only
     one that can land in a visible digit is u_{h−1}, the kept cut digit's u. That is the single visiting token
     (symabove/sympos: always slot 2 of the d0 just above, offset within 2^15). Item counts above change by ins(P)
     or by the M being consumed, which is the visible part only.
   - **WM / WM1**: the passed digits become (0, x+1, y), no move. WM1 rewrites only visible digits between the
     blocker and the next M.
   - normalize merges d1(·, 0) and d1(0, ·) items with neighbours. With hidden tokens ≥ 2^30 this never fires on a
     hidden item, so it acts on visible items only.
4. **The visiting token** is read only (i) by next_special as above, while it sits in the visible d0, and (ii) by
   the next Oout, which moves it back down. Its value is the kept cut digit's u, which symkeep2 tracks exactly
   (≥ 1.2·10^10 throughout).

Conclusion. The visible configuration after each event is a function of the visible configuration before, the
arrival count (which is the same in R and T by point 4 of the shape), and the threshold outcomes above. Each
threshold outcome holds for every hidden value ≥ 2^31 + 65,535, and the computed budget guarantees that. This is
`SafeM` for this machine. What remains is purely formal: writing it as a Lean/Coq statement over absm.step. The
rules themselves are already checked against the TM by the oracle run, and the carry rule is proved in
lean/Counter.lean.
