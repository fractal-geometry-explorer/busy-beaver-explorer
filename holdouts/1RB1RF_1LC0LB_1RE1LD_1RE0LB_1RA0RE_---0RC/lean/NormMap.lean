/-!
# The burst clean-up after the collision, arithmetic side

After the collision, the tail behind the full end counter reads as a base-3 number `v` (lowest digit first,
`1001` = 0, `1000` = 1, `1011` = 2, a marked word = the half digit). A carry adds 2; a trip is the block's
E-send: below the lowest nonzero digit nothing changes, a 1 becomes a half digit and then 0 (two trips), and a 2
becomes 0 with the number above gaining 4. On the part `u` above the trailing zero digits this is the map
`g u = u / 3 + 4` (if `u % 3 = 2`) or `u / 3` (otherwise), up to the trailing zeros. This file proves that every
orbit of `g` ends at 0 (the tail is clean again) or at the fixed point 5 (digits 2, 1: one walking defect `2 0`),
and bounds the number of steps.
-/

namespace NormMap

def g (u : Nat) : Nat := if u % 3 = 2 then u / 3 + 4 else u / 3

def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => iter f n (f x)

theorem iter_add (f : Nat → Nat) (m n x : Nat) : iter f (m + n) x = iter f n (iter f m x) := by
  induction m generalizing x with
  | zero => simp [iter]
  | succ m ih =>
    rw [Nat.add_right_comm]; simp only [iter]; exact ih (f x)

theorem g_zero : g 0 = 0 := by decide
theorem g_five : g 5 = 5 := by decide

theorem g_lt (u : Nat) (h : 6 < u) : g u < u := by
  unfold g; split <;> omega

theorem g_le (u : Nat) (_h : 6 < u) : g u ≤ u / 3 + 4 := by
  unfold g; split <;> omega

/-- The orbit of every `u` reaches 0 or 5 within `u + 6` steps (in fact O(log u)). -/
theorem reach : ∀ u, ∃ n, n ≤ u + 6 ∧ (iter g n u = 0 ∨ iter g n u = 5) := by
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h : u ≤ 6
    · -- finite check
      have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨3, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨4, by decide, by decide⟩
    · obtain ⟨n, hn, hr⟩ := ih (g u) (g_lt u (by omega))
      refine ⟨n + 1, ?_, ?_⟩
      · have := g_lt u (by omega); omega
      · simpa [iter] using hr

/-- Once at 0 or 5 the orbit stays there. -/
theorem stay (n : Nat) : iter g n 0 = 0 ∧ iter g n 5 = 5 := by
  induction n with
  | zero => simp [iter]
  | succ n ih => simp only [iter, g_zero, g_five]; exact ih

/-- Logarithmic bound: while `u > 6` one step at least about divides by 3. Concretely `3 * g u ≤ u + 12`. -/
theorem g_third (u : Nat) : 3 * g u ≤ u + 12 := by
  unfold g; split <;> omega

/-- The step count: below `3^k + 6` the orbit reaches 0 or 5 within `k + 4` steps. -/
theorem reach_log : ∀ k u, u < 3 ^ k + 6 → ∃ n, n ≤ k + 4 ∧ (iter g n u = 0 ∨ iter g n u = 5) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by simp at hu; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨3, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨2, by decide, by decide⟩
    · exact ⟨0, by decide, by decide⟩
    · exact ⟨4, by decide, by decide⟩
  | succ k ih =>
    intro u hu
    by_cases h : u < 3 ^ k + 6
    · obtain ⟨n, hn, hr⟩ := ih u h; exact ⟨n, by omega, hr⟩
    · have h3 : 3 ^ (k + 1) = 3 * 3 ^ k := by rw [Nat.pow_succ]; omega
      have hg : g u < 3 ^ k + 6 := by have := g_third u; omega
      obtain ⟨n, hn, hr⟩ := ih (g u) hg
      exact ⟨n + 1, by omega, by simpa [iter] using hr⟩

end NormMap
