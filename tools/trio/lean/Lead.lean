import OpenRun

/-!
# What the leading digits decide

How many looks clear a long block depends on all its digits. How many visits those looks send on does not: whatever the lower digits are,
they reach the top ones as a carry of at most 5 (`carry_top`). When all six carries lead to the same end (`tops`), the leading digits
decide it (`glider_of`). `Passage.lean` uses this for 14 blocks.
-/

set_option exponentiation.threshold 5000
set_option maxRecDepth 20000

namespace Trio

open TM

/-- The visits sent on by a block of `b` digits that is given any number `w`, its overflow included. -/
def sent (b w : Nat) : Nat := w / 3 ^ b + (wc b (w % 3 ^ b)).2

theorem sent_succ (b w : Nat) : sent (b + 1) w = sent b (w / 3 + if w % 3 = 2 then 4 else 0) := by
  have hp := pow3_pos b
  have e1 : w % 3 ^ (b + 1) % 3 = w % 3 := Nat.mod_mod_of_dvd w ⟨3 ^ b, pow3_succ b⟩
  have e2 : w % 3 ^ (b + 1) / 3 = w / 3 % 3 ^ b := by rw [pow3_succ, Nat.mod_mul_right_div_self]
  have e3 : w / 3 ^ (b + 1) = w / 3 / 3 ^ b := by rw [pow3_succ, Nat.div_div_eq_div_mul]
  unfold sent
  rw [wc, e1, e2, e3]
  have h3 : w % 3 < 3 := Nat.mod_lt _ (by decide)
  by_cases h0 : w % 3 = 0
  · simp [h0]
  by_cases h1 : w % 3 = 1
  · simp [h1]
  have h2 : w % 3 = 2 := by omega
  simp only [h2, ite_true, (by decide : ¬ 2 = 0), (by decide : ¬ 2 = 1), ite_false]
  have e4 : (w / 3 % 3 ^ b + 4) % 3 ^ b = (w / 3 + 4) % 3 ^ b := by rw [Nat.mod_add_mod]
  have e5 : w / 3 / 3 ^ b + (w / 3 % 3 ^ b + 4) / 3 ^ b = (w / 3 + 4) / 3 ^ b := by
    have h := Nat.div_add_mod (w / 3) (3 ^ b)
    have : w / 3 + 4 = w / 3 % 3 ^ b + 4 + 3 ^ b * (w / 3 / 3 ^ b) := by omega
    rw [this, Nat.add_mul_div_left _ _ hp, Nat.add_comm]
  rw [e4, ← e5, Nat.add_assoc]

/-- The lower `a` digits reach the others as a carry of at most 5. -/
theorem carry_top (b a : Nat) : ∀ w u, u ≤ 5 → ∃ s, s ≤ 5 ∧ sent (a + b) (w + u) = sent b (w / 3 ^ a + s) := by
  induction a with
  | zero => intro w u hu; exact ⟨u, hu, by rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]⟩
  | succ a ih =>
    intro w u hu
    obtain ⟨u', h1, h2⟩ : ∃ u', u' ≤ 5 ∧ (w + u) / 3 + (if (w + u) % 3 = 2 then 4 else 0) = w / 3 + u' := by
      refine ⟨(w + u) / 3 + (if (w + u) % 3 = 2 then 4 else 0) - w / 3, ?_, ?_⟩ <;> split <;> omega
    obtain ⟨s, h3, h4⟩ := ih (w / 3) u' h1
    exact ⟨s, h3, by rw [Nat.add_right_comm a 1 b, sent_succ, h2, h4, pow3_succ, Nat.div_div_eq_div_mul]⟩

/-- `tops b t e`: whatever carry comes to the top digits `t`, they send on `e`. -/
def tops (b t e : Nat) : Bool := (List.range 6).all fun s => sent b (t + s) == e

theorem glider_of {a b v t e : Nat} (hv : v < 3 ^ (a + b)) (ht : v / 3 ^ a = t) (h : tops b t e = true) : (wc (a + b) v).2 = e := by
  obtain ⟨s, h1, h2⟩ := carry_top b a v 0 (by decide)
  have h3 : sent (a + b) v = (wc (a + b) v).2 := by unfold sent; rw [Nat.div_eq_of_lt hv, Nat.mod_eq_of_lt hv, Nat.zero_add]
  rw [Nat.add_zero, h3, ht] at h2
  rw [h2]
  exact beq_iff_eq.mp (List.all_eq_true.mp h s (List.mem_range.mpr (by omega)))

theorem looks_le (m : Nat) : ∀ v, (wc m v).1 ≤ 2 * m := by
  induction m with
  | zero => intro v; exact Nat.le_refl _
  | succ m ih =>
    intro v
    have h1 := ih (v / 3)
    have h2 := ih ((v / 3 + 4) % 3 ^ m)
    unfold wc; split
    · omega
    · split
      · show (wc m (v / 3)).1 + 2 ≤ _; omega
      · show (wc m ((v / 3 + 4) % 3 ^ m)).1 + 1 ≤ _; omega

theorem lead_arith {a b c Z P H q : Nat} (h1 : 81 * q * b + 1 ≤ c * H) (h2 : c * H + 1 ≤ 81 * (q + 1) * a)
    (lo : a * Z ≤ H * P) (hi : H * P ≤ b * Z) (hZ : 4000 * H ≤ Z) :
    81 * (q * P) + 1000 ≤ c * Z ∧ c * Z + 4000 ≤ 81 * ((q + 1) * P) := by
  have hH : 0 < H := by rcases Nat.eq_zero_or_pos H with h | h; · subst h; simp at h1
                        · exact h
  have a1 := Nat.mul_le_mul_left (81 * q) hi
  have a2 := Nat.mul_le_mul_left (81 * (q + 1)) lo
  have a3 := Nat.mul_le_mul_right Z h1
  have a4 := Nat.mul_le_mul_right Z h2
  rw [Nat.add_mul, Nat.one_mul] at a3 a4
  rw [← Nat.mul_assoc _ b] at a1
  rw [← Nat.mul_assoc _ a] at a2
  rw [show c * H * Z = H * (c * Z) by ac_rfl] at a3 a4
  constructor
  · apply Nat.le_of_mul_le_mul_left _ hH
    rw [Nat.mul_add, show H * (81 * (q * P)) = 81 * q * (H * P) by ac_rfl]; omega
  · apply Nat.le_of_mul_le_mul_left _ hH
    rw [Nat.mul_add, show H * (81 * ((q + 1) * P)) = 81 * (q + 1) * (H * P) by ac_rfl]; omega

end Trio
