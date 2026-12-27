import Arith.Size
import Arith.Defs

/-! # Reading one block, by intervals

Sizes are kept as `th a * 2^P` between two integers.  `rd` decides, from such intervals alone, what the counter does with the
next block; it gives `none` when the intervals do not decide a comparison (or in a case that never comes up).
`rd_sound` says that its answers are right. -/

namespace H97509
open Real

def Prec.Ok (K : Prec) : Prop := (3 ≤ K.E ∧ K.E ≤ K.P) ∧ (K.two.1 : ℝ) ≤ L 2 * K.D ∧ L 2 * K.D ≤ K.two.2

/-- `th a` is in the interval -/
def In (K : Prec) (i : ℤ × ℤ) (a : ℕ) : Prop := 0 < a ∧ (i.1 : ℝ) ≤ th a * K.D ∧ th a * K.D ≤ i.2

theorem pv_eq (m : ℕ) : pv m = v m % 2 := by
  have : ∀ k, v (3*k) % 2 = 0 ∧ v (3*k+1) % 2 = 1 ∧ v (3*k+2) % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have a1 : v (3*k+3) = v (3*k+2) + v (3*k+1) + 2 := rfl
      have a2 : v (3*k+3+1) = v (3*k+3) + v (3*k+2) + 2 := rfl
      have a3 : v (3*k+3+2) = v (3*k+3+1) + v (3*k+3) + 2 := rfl
      rw [show 3*(k+1) = 3*k+3 by ring]
      omega
  obtain ⟨h0, h1, h2⟩ := this (m/3)
  unfold pv
  rcases (by omega : m = 3*(m/3) ∨ m = 3*(m/3)+1 ∨ m = 3*(m/3)+2) with h | h | h <;> rw [h] <;> split <;> omega

variable {K : Prec}

theorem Prec.D_pos : (0:ℝ) < K.D := by unfold Prec.D; push_cast; positivity
theorem Prec.e_eq (h : K.E ≤ K.P) : (K.e : ℝ) = ep K.E * K.D := by
  unfold Prec.D Prec.e ep; push_cast
  rw [div_mul_eq_mul_div, one_mul, eq_div_iff (by positivity), ← pow_add]; congr 1; omega

/-- integer comparisons to real ones -/
theorem cmp_le (h : K.E ≤ K.P) {i : ℤ × ℤ} {a : ℕ} (ha : In K i a) {y : ℤ} {z : ℝ} (hz : (y:ℝ) ≤ z * K.D) (c : i.2 + K.e ≤ y) :
    th a ≤ z - ep K.E := by
  have c' : (i.2:ℝ) + K.e ≤ y := by exact_mod_cast c
  rw [Prec.e_eq h] at c'
  have := ha.2.2
  have : (th a + ep K.E) * K.D ≤ z * K.D := by rw [add_mul]; linarith
  linarith [le_of_mul_le_mul_right this Prec.D_pos]

theorem cmp_ge (h : K.E ≤ K.P) {i : ℤ × ℤ} {a : ℕ} (ha : In K i a) {y : ℤ} {z : ℝ} (hz : z * K.D ≤ y) (c : y + K.e ≤ i.1) :
    z + ep K.E ≤ th a := by
  have c' : (y:ℝ) + K.e ≤ i.1 := by exact_mod_cast c
  rw [Prec.e_eq h] at c'
  have := ha.2.1
  have : (z + ep K.E) * K.D ≤ th a * K.D := by rw [add_mul]; linarith
  exact le_of_mul_le_mul_right this Prec.D_pos

theorem lt_level (hK : K.Ok) {i a} (ha : In K i a) {l : ℕ} (hl : 2*K.E + 40 ≤ l) (c : i.2 + K.e ≤ l * K.D) : a + 10 ≤ v l :=
  lt_v hK.1.1 hl ha.1 (cmp_le hK.1.2 ha (z := l) (by push_cast; rfl) c)
theorem gt_level (hK : K.Ok) {i a} (ha : In K i a) {l : ℕ} (hl : 2*K.E + 40 ≤ l) (c : l * K.D + K.e ≤ i.1) : v l + 10 ≤ a :=
  gt_v hK.1.1 hl ha.1 (cmp_ge hK.1.2 ha (z := l) (by push_cast; rfl) c)
theorem lt_level2 (hK : K.Ok) {i a} (ha : In K i a) {l : ℕ} (hl : 2*K.E + 40 ≤ l) (c : i.2 + K.e ≤ l * K.D + K.two.1) :
    a + 10 ≤ 2 * v l :=
  lt_two_v hK.1.1 hl ha.1 (cmp_le hK.1.2 ha (z := l + L 2) (by push_cast; linarith [hK.2.1]) c)
theorem above2 (hK : K.Ok) {i a} (ha : In K i a) {l : ℕ} (hl : 2*K.E + 40 ≤ l) (c : l * K.D + K.two.2 + K.e ≤ i.1) :
    2 * v l + 10 ≤ a :=
  gt_two_v hK.1.1 hl ha.1 (cmp_ge hK.1.2 ha (z := l + L 2) (by push_cast; linarith [hK.2.2]) c)

theorem ups_sound (hK : K.Ok) {m p : ℕ} {i : ℤ × ℤ} {a c : ℕ} (ha : In K i a) (hm : 2*K.E + 40 ≤ m) (h1 : 1 ≤ c) (h3 : c ≤ 6)
    (hp : (a+c) % 2 = p) {l p' : ℕ} (h : ups K m p i = some (l, p')) (y : List ℕ) :
    ∃ x, Go K.up m (a+c) y l x y ∧ 1 ≤ x ∧ x ≤ v l ∧ x % 2 = p' ∧ m ≤ l := by
  have e0 := v_two m
  unfold ups at h
  split at h
  · rename_i c1; cases h
    exact ⟨_, .refl _ _ _ _, by omega, by have := lt_level hK ha hm c1; omega, hp, le_refl _⟩
  split at h
  · rename_i c1 c2; cases h
    have b1 := gt_level hK ha hm c2.1
    have b2 := lt_level hK ha (l := m+2) (by omega) (by push_cast; exact c2.2)
    exact ⟨_, .up y (by omega), by omega, by omega, by rw [pv_eq]; omega, by omega⟩
  split at h
  · rename_i c1 c2 c3; cases h
    have b1 := gt_level hK ha (l := m+2) (by omega) (by push_cast; exact c3.1)
    have b2 := lt_level2 hK ha (l := m+2) (by omega) (by push_cast; exact c3.2)
    exact ⟨_, (Go.up y (by omega)).trans (.up y (by omega)), by omega, by omega, by rw [pv_eq]; omega, by omega⟩
  split at h
  · rename_i c1 c2 c3 c4; cases h
    have b1 := above2 hK ha (l := m+2) (by omega) (by push_cast; exact c4.1)
    have b2 := lt_level hK ha (l := m+4) (by omega) (by push_cast; exact c4.2)
    have e1 : v (m+3) = v (m+2) + v (m+1) + 2 := rfl
    have e2 : v (m+4) = v (m+3) + v (m+2) + 2 := rfl
    exact ⟨_, ((Go.up y (by omega)).trans (.up y (by omega))).trans (.up (m := m+2) y (by omega)),
      by omega, by omega, by omega, by omega⟩
  · cases h

theorem fine_sound (hK : K.Ok) {l : ℕ} {i : ℤ × ℤ} {a c : ℕ} (ha : In K i a) (hl : 2*K.E + 40 ≤ l) (hc : c ≤ 6)
    (h : fine K l i = true) : ¬ Bad l (a+c) ∧ (K.up = false → a+c ≤ v (l+3)) := by
  have e1 : v (l+3) = v (l+2) + v (l+1) + 2 := rfl
  have e2 := v_two l
  unfold Bad
  unfold fine at h
  rcases of_decide_eq_true h with h | ⟨h1, h2⟩ | ⟨h0, h1, h2⟩
  · have := lt_level hK ha (l := l+1) (by omega) (by push_cast; exact h); exact ⟨by omega, fun _ => by omega⟩
  · have := gt_level hK ha (l := l+1) (by omega) (by push_cast; exact h1)
    have := lt_level hK ha (l := l+3) (by omega) (by push_cast; exact h2); exact ⟨by omega, fun _ => by omega⟩
  · have := gt_level hK ha (l := l+3) (by omega) (by push_cast; exact h1)
    have := lt_level2 hK ha (l := l+3) (by omega) (by push_cast; exact h2); exact ⟨by omega, fun e => by simp [h0] at e⟩

theorem zeros_sound (hK : K.Ok) {k : ℤ × ℤ} {b : ℕ} (hb : In K k b) (n : ℕ) (l p q x c : ℕ) (hl : 2*K.E + 40 ≤ l) (hx : 1 ≤ x)
    (hx' : x ≤ v l) (hp : x % 2 = p) (hq : (b+c) % 2 = q) (hc : c + n ≤ 3) {m' p' : ℕ} (h : zeros K n l p q k = some (m', p'))
    (y : List ℕ) : ∃ c', Go K.up l x ((b+c) :: y) m' (b+c') y ∧ 1 ≤ c' ∧ c' ≤ 3 ∧ (b+c') % 2 = p' ∧ l < m' ∧ c' + l = m' + c := by
  induction n generalizing l p q x c with
  | zero => cases h
  | succ n ih =>
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 2 := ⟨l - 2, by omega⟩
    have g := Go.climb (u := K.up) ((b+c) :: y) hx hx'
    unfold zeros at h
    split at h
    · rename_i c1; cases h
      rw [ite_eq_left (by rw [hp, c1, pv_eq])] at g
      exact ⟨c+1, g.trans (.eat (m+1) (b+c) y), by omega, by omega, by omega, by omega, by omega⟩
    · rename_i c1
      split at h
      · rename_i c2
        rw [ite_eq_right (by rw [hp, ← pv_eq]; exact c1)] at g
        have hv : 3 ≤ v (m+3) := v_mono (show 2 ≤ m+3 by omega)
        obtain ⟨c', g', r1, r2, r3, r4⟩ := ih (m+3) 1 ((q+1) % 2) (if v (m+3) < b+c then 3 else 1) (c+1) (by omega) (by split <;> omega)
          (by split <;> omega) (by split <;> omega) (by omega) (by omega) h
        exact ⟨c', (g.trans (.zero (m+1) (b+c) y (fine_sound hK hb hl (by omega) c2).1 (fine_sound hK hb hl (by omega) c2).2)).trans g', r1, r2, r3, by omega, by omega⟩
      · cases h

/-- **One block.** -/
theorem rd_sound (hK : K.Ok) {m p q : ℕ} {i k : ℤ × ℤ} {a b c : ℕ} (ha : In K i a) (hb : In K k b) (hm : 2*K.E + 40 ≤ m)
    (h1 : 1 ≤ c) (h3 : c ≤ 3) (hp : (a+c) % 2 = p) (hq : b % 2 = q) {m' p' : ℕ} (h : rd K m p i q k = some (m', p'))
    (y : List ℕ) : ∃ c', Go K.up m (a+c) (b :: y) m' (b+c') y ∧ 1 ≤ c' ∧ c' ≤ 3 ∧ (b+c') % 2 = p' ∧ m < m' := by
  unfold rd at h
  split at h
  · cases h
  · rename_i l p1 hu
    obtain ⟨x, g, r1, r2, r3, r4⟩ := ups_sound hK ha hm h1 (by omega) hp hu (b :: y)
    obtain ⟨c', g', s1, s2, s3, s4⟩ := zeros_sound hK hb 3 l p1 q x 0 (by omega) r1 r2 r3 hq (by omega) h y
    exact ⟨c', g.trans g', s1, s2, s3, by omega⟩

#print axioms rd_sound

end H97509
