import Base

/-!
# The window schedule of 1RB1RF_1LC0LB_1RE1LD_1RE0LB_1RA0RE_---0RC for every width

For each width w ≥ 13, `oA w` is the A-orbit of the window at the E→A flip of width w and `oE w` the E-orbit that
follows it.  The pair depends only on (w - 13) mod 54 (`tabA`, `tabE`: indices into `orbitsA` and `orbitsE`, from
`py/sched_tables.py`): the window after N = 3·2^w bounces of a cycle of length 81 or 243 depends only on 3·2^w mod
81 or mod 243, that is on 2^w mod 81, which has period 54.

* `oA_facts`, `oE_facts`: the `OrbitFacts` of both; `oA_13`: `oA 13 = oA13` (Base.lean);
* `join1`: A-mode ends where E-mode starts, `wins ((oA w).at N) = wins ((oE w).at 0)`;
* `join2`: E-mode ends at the next flip, `wins ((oE w).at N) = wins ((oA (w + 1)).at 0)`;
* the four send counts of the epoch, `aA`, `eA`, `eE`, `aE` (A-mode's A- and E-sends, E-mode's E- and A-sends), as
  closed forms (`cntF`: pre-period sum + whole cycles + part of a cycle) proved equal to `cnt` (`aA_eq` ...), with
  `aA_pre` / `eE_pre`: A-mode's A-sends and E-mode's E-sends all come from the pre-period, so `aA w` is one of
  0, 8, 16, 32, 40 (`aA_vals`).  The examples at the end agree with `py/epochproof.py`.

Kernel only.
-/

namespace H154101

open TM

/-- The A-orbit (index into `orbitsA`) at the flip of width 13 + r. -/
def tabA : List Nat := [25, 6, 28, 1, 22, 9, 16, 20, 12, 23, 1, 13, 6, 26, 5, 35, 32, 29, 24, 7, 27, 2, 21, 10, 15, 18, 14, 21, 0, 14, 8, 24, 4, 33, 31, 27, 26, 8, 29, 0, 23, 11, 17, 19, 13, 22, 2, 12, 7, 25, 3, 34, 30, 28]
/-- The E-orbit (index into `orbitsE`) after the A-mode of width 13 + r. -/
def tabE : List Nat := [2, 15, 7, 9, 4, 13, 1, 16, 6, 10, 3, 14, 0, 17, 8, 11, 5, 12, 2, 15, 7, 9, 4, 13, 1, 16, 6, 10, 3, 14, 0, 17, 8, 11, 5, 12, 2, 15, 7, 9, 4, 13, 1, 16, 6, 10, 3, 14, 0, 17, 8, 11, 5, 12]

def oA (w : Nat) : Orbit := orbitsA.getD (tabA.getD ((w - 13) % 54) 0) ⟨[], []⟩
def oE (w : Nat) : Orbit := orbitsE.getD (tabE.getD ((w - 13) % 54) 0) ⟨[], []⟩

theorem oA_13 : oA 13 = oA13 := rfl

theorem getD_mem' {α : Type} (l : List α) (d : α) : ∀ i, i < l.length → l.getD i d ∈ l := by
  intro i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  exact List.getElem_mem hi

theorem tab_lt : ∀ r, r < 54 → tabA.getD r 0 < 36 ∧ tabE.getD r 0 < 18 := by decide +kernel

theorem oA_mem (w : Nat) : oA w ∈ orbitsA :=
  getD_mem' _ _ _ (by rw [show orbitsA.length = 36 by decide +kernel]; exact (tab_lt _ (Nat.mod_lt _ (by decide))).1)

theorem oE_mem (w : Nat) : oE w ∈ orbitsE :=
  getD_mem' _ _ _ (by rw [show orbitsE.length = 18 by decide +kernel]; exact (tab_lt _ (Nat.mod_lt _ (by decide))).2)

theorem oA_facts (w : Nat) : OrbitFacts .A .E 81 (oA w) := orbitsA_facts _ (oA_mem w)
theorem oE_facts (w : Nat) : OrbitFacts .E .A 243 (oE w) := orbitsE_facts _ (oE_mem w)

/-! ## Reduction to the 54 residues -/

theorem pre_small : orbitsA.all (fun o => decide (o.pre.length ≤ 300)) = true ∧
    orbitsE.all (fun o => decide (o.pre.length ≤ 300)) = true := by decide +kernel

theorem oA_pre (w : Nat) : (oA w).pre.length ≤ 300 := by
  have h := pre_small.1; simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h _ (oA_mem w)
theorem oE_pre (w : Nat) : (oE w).pre.length ≤ 300 := by
  have h := pre_small.2; simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h _ (oE_mem w)

/-- Past the pre-period, the bounce along an orbit with cycle length 81 depends only on the count mod 81. -/
theorem at_mod81 (o : Orbit) (hc : o.cyc.length = 81) (N M : Nat) (hN : o.pre.length ≤ N) (hM : o.pre.length ≤ M)
    (h : N % 81 = M % 81) : o.at N = o.at M := by
  unfold Orbit.at
  simp only [show ¬ N < o.pre.length by omega, show ¬ M < o.pre.length by omega, ↓reduceIte, hc]
  congr 1; omega

theorem at_mod243 (o : Orbit) (hc : o.cyc.length = 243) (N M : Nat) (hN : o.pre.length ≤ N) (hM : o.pre.length ≤ M)
    (h : N % 243 = M % 243) : o.at N = o.at M := by
  unfold Orbit.at
  simp only [show ¬ N < o.pre.length by omega, show ¬ M < o.pre.length by omega, ↓reduceIte, hc]
  congr 1; omega

theorem pow_red' (r q : Nat) : 2 ^ (13 + r + 54 * q) % 81 = 2 ^ (13 + r) % 81 := by
  rw [Nat.pow_add, Nat.pow_mul, Nat.mul_mod, Nat.pow_mod (2 ^ 54)]
  simp

/-- The width `w ≥ 13` as `13 + r + 54 q`: `2^w mod 81` depends on `r` only. -/
theorem pow_red (w : Nat) (hw : 13 ≤ w) : 2 ^ w % 81 = 2 ^ (13 + (w - 13) % 54) % 81 := by
  have e : 13 + (w - 13) % 54 + 54 * ((w - 13) / 54) = w := by omega
  have h := pow_red' ((w - 13) % 54) ((w - 13) / 54)
  rw [e] at h; exact h

theorem big (w : Nat) (hw : 13 ≤ w) : 24576 ≤ 3 * 2 ^ w := by
  have : 2 ^ 13 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have h13 : (2 : Nat) ^ 13 = 8192 := by decide
  omega

theorem mod81 (w : Nat) (hw : 13 ≤ w) : 3 * 2 ^ w % 81 = 3 * 2 ^ (13 + (w - 13) % 54) % 81 := by
  rw [Nat.mul_mod, pow_red w hw, ← Nat.mul_mod]

theorem mod243 (w : Nat) (hw : 13 ≤ w) : 3 * 2 ^ w % 243 = 3 * 2 ^ (13 + (w - 13) % 54) % 243 := by
  rw [show (243 : Nat) = 3 * 81 by rfl, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, pow_red w hw]

theorem oA_res (w : Nat) : oA w = oA (13 + (w - 13) % 54) := by
  unfold oA; rw [show (13 + (w - 13) % 54 - 13) % 54 = (w - 13) % 54 by omega]
theorem oE_res (w : Nat) : oE w = oE (13 + (w - 13) % 54) := by
  unfold oE; rw [show (13 + (w - 13) % 54 - 13) % 54 = (w - 13) % 54 by omega]

/-! ## The joins -/

theorem join1_res : ∀ r, r < 54 →
    wins ((oA (13 + r)).at (3 * 2 ^ (13 + r))) = wins ((oE (13 + r)).at 0) := by decide +kernel

theorem join2_res : ∀ r, r < 54 →
    wins ((oE (13 + r)).at (3 * 2 ^ (13 + r))) = wins ((oA (13 + (r + 1) % 54)).at 0) := by decide +kernel

/-- A-mode of width `w` ends where E-mode starts. -/
theorem join1 (w : Nat) (hw : 13 ≤ w) : wins ((oA w).at (3 * 2 ^ w)) = wins ((oE w).at 0) := by
  have r54 : (w - 13) % 54 < 54 := Nat.mod_lt _ (by decide)
  have e : (oA w).at (3 * 2 ^ w) = (oA (13 + (w - 13) % 54)).at (3 * 2 ^ (13 + (w - 13) % 54)) := by
    rw [← oA_res w]
    exact at_mod81 _ (oA_facts w).2.1 _ _ (by have := oA_pre w; have := big w hw; omega)
      (by have := oA_pre w; have := big (13 + (w - 13) % 54) (by omega); omega) (mod81 w hw)
  rw [e, join1_res _ r54, ← oE_res]

/-- E-mode of width `w` ends at the flip of width `w + 1`. -/
theorem join2 (w : Nat) (hw : 13 ≤ w) : wins ((oE w).at (3 * 2 ^ w)) = wins ((oA (w + 1)).at 0) := by
  have r54 : (w - 13) % 54 < 54 := Nat.mod_lt _ (by decide)
  have e : (oE w).at (3 * 2 ^ w) = (oE (13 + (w - 13) % 54)).at (3 * 2 ^ (13 + (w - 13) % 54)) := by
    rw [← oE_res w]
    exact at_mod243 _ (oE_facts w).2.1 _ _ (by have := oE_pre w; have := big w hw; omega)
      (by have := oE_pre w; have := big (13 + (w - 13) % 54) (by omega); omega) (mod243 w hw)
  rw [e, join2_res _ r54, oA_res (w + 1), show (w + 1 - 13) % 54 = ((w - 13) % 54 + 1) % 54 by omega]

/-! ## The four counts -/

/-- The count in closed form past the pre-period: pre-period sum, whole cycles, part of a cycle. -/
def cntF (o : Orbit) (s : St) (N : Nat) : Nat :=
  sumTo (fun j => (bounceSends (o.pre.getD j 0)).count s) o.pre.length +
    ((N - o.pre.length) / o.cyc.length) * sumTo (fun j => (bounceSends (o.cyc.getD j 0)).count s) o.cyc.length +
    sumTo (fun j => (bounceSends (o.cyc.getD j 0)).count s) ((N - o.pre.length) % o.cyc.length)

theorem cnt_F (o : Orbit) (hc : 0 < o.cyc.length) (s : St) (N : Nat) (hN : o.pre.length < N) :
    cnt o s N = cntF o s N := by
  rw [cnt_closed o hc s N]; unfold cntClosed cntF; simp only [show ¬ N ≤ o.pre.length by omega, ↓reduceIte]

/-- A-mode of width `w`: A-sends. -/
def aA (w : Nat) : Nat := cntF (oA w) .A (3 * 2 ^ w)
/-- A-mode of width `w`: E-sends. -/
def eA (w : Nat) : Nat := cntF (oA w) .E (3 * 2 ^ w)
/-- E-mode of width `w`: E-sends. -/
def eE (w : Nat) : Nat := cntF (oE w) .E (3 * 2 ^ w)
/-- E-mode of width `w`: A-sends (the block number at the next flip). -/
def aE (w : Nat) : Nat := cntF (oE w) .A (3 * 2 ^ w)

theorem aA_eq (w : Nat) (hw : 13 ≤ w) : cnt (oA w) .A (3 * 2 ^ w) = aA w :=
  cnt_F _ (by rw [(oA_facts w).2.1]; decide) _ _ (by have := oA_pre w; have := big w hw; omega)
theorem eA_eq (w : Nat) (hw : 13 ≤ w) : cnt (oA w) .E (3 * 2 ^ w) = eA w :=
  cnt_F _ (by rw [(oA_facts w).2.1]; decide) _ _ (by have := oA_pre w; have := big w hw; omega)
theorem eE_eq (w : Nat) (hw : 13 ≤ w) : cnt (oE w) .E (3 * 2 ^ w) = eE w :=
  cnt_F _ (by rw [(oE_facts w).2.1]; decide) _ _ (by have := oE_pre w; have := big w hw; omega)
theorem aE_eq (w : Nat) (hw : 13 ≤ w) : cnt (oE w) .A (3 * 2 ^ w) = aE w :=
  cnt_F _ (by rw [(oE_facts w).2.1]; decide) _ _ (by have := oE_pre w; have := big w hw; omega)

theorem sumTo_zero (f : Nat → Nat) (n : Nat) (h : ∀ k, k < n → f k = 0) : sumTo f n = 0 := by
  rw [sumTo_congr (g := fun _ => 0) n h]
  clear h
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumTo]; rw [ih]

/-- An orbit's cycle makes no sends in its own mode. -/
theorem cyc_zero {m m' : St} {n : Nat} {o : Orbit} (hm : m ≠ m') (h : OrbitFacts m m' n o) (k : Nat)
    (hk : k ≤ o.cyc.length) : sumTo (fun j => (bounceSends (o.cyc.getD j 0)).count m) k = 0 := by
  apply sumTo_zero; intro j hj
  have e := o.at_ge j
  rw [Nat.mod_eq_of_lt (by omega)] at e
  rw [← e, List.count_eq_zero]
  intro hmem
  exact hm ((h.2.2.2.2.1 _ (by omega) m hmem))

/-- A-mode's A-sends all come from the pre-period. -/
theorem aA_pre (w : Nat) : aA w = sumTo (fun j => (bounceSends ((oA w).pre.getD j 0)).count .A) (oA w).pre.length := by
  have h := oA_facts w
  have hc : 0 < (oA w).cyc.length := by rw [h.2.1]; decide
  unfold aA cntF
  rw [cyc_zero (by decide) h _ (Nat.le_refl _), cyc_zero (by decide) h _ (Nat.le_of_lt (Nat.mod_lt _ hc))]
  simp

/-- E-mode's E-sends all come from the pre-period. -/
theorem eE_pre (w : Nat) : eE w = sumTo (fun j => (bounceSends ((oE w).pre.getD j 0)).count .E) (oE w).pre.length := by
  have h := oE_facts w
  have hc : 0 < (oE w).cyc.length := by rw [h.2.1]; decide
  unfold eE cntF
  rw [cyc_zero (by decide) h _ (Nat.le_refl _), cyc_zero (by decide) h _ (Nat.le_of_lt (Nat.mod_lt _ hc))]
  simp

theorem aA_vals_res : ∀ r, r < 54 →
    let x := sumTo (fun j => (bounceSends ((oA (13 + r)).pre.getD j 0)).count .A) (oA (13 + r)).pre.length
    x = 0 ∨ x = 8 ∨ x = 16 ∨ x = 32 ∨ x = 40 := by decide +kernel

/-- A-mode makes 0, 8, 16, 32 or 40 A-sends. -/
theorem aA_vals (w : Nat) : aA w = 0 ∨ aA w = 8 ∨ aA w = 16 ∨ aA w = 32 ∨ aA w = 40 := by
  rw [aA_pre, oA_res]; exact aA_vals_res _ (Nat.mod_lt _ (by decide))

/-! ## Agreement with `py/epochproof.py` -/

example : aA 13 = 32 ∧ eA 13 = 4824 ∧ eE 13 = 32 ∧ aE 13 = 3232 := by decide +kernel
example : aA 14 = 32 ∧ eA 14 = 9656 ∧ eE 14 = 8 ∧ aE 14 = 6472 := by decide +kernel
example : aA 40 = 8 ∧ eA 40 = 651562446080 ∧ eE 40 = 40 ∧ aE 40 = 434374964056 := by decide +kernel
example : aA 60 = 0 ∧ eA 60 = 683212743470724080 ∧ eE 60 = 8 ∧ aE 60 = 455475162313816088 := by decide +kernel
example : aA 66 = 40 ∧ eA 66 = 43725615582126344536 ∧ eE 66 = 32 ∧ aE 66 = 29150410388084229712 := by decide +kernel
example : aA 67 = 32 ∧ eA 67 = 87451231164252689112 ∧ eE 67 = 32 ∧ aE 67 = 58300820776168459424 := by decide +kernel
example : aA 68 = 32 ∧ eA 68 = 174902462328505378232 ∧ eE 68 = 8 ∧ aE 68 = 116601641552336918856 := by decide +kernel

end H154101
