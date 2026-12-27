import Doucette
import TM.FewStarts

/-!
# 1RB0RB_1LB0LC_1RD1LC_1RE0RA_0RF1RA_---1LB: few starts reach a halting power

The sequence is `(D, r) -> (D + a/3 + a%3 + v + r + 1, 1)` for `D = 3^v a` with `3 ∤ a`.  For `D = 3^v` it halts if `v + r = 1 mod 3`.
So a term can be found again from the next one and a small code (mostly the exponent `v`), and terms below `2^m` have `v < m`.
`TM.FewStarts` turns this into a count: `few_starts` bounds how many of the starts below `2^m` halt within `R` rounds, by a power of a
number not much larger than `m`.
-/

namespace H86694

open TM.FewStarts

/-- The size of `D` in terms of its exponent `v` and the rest `a`. -/
theorem size_facts {b : Nat} (hb : 2 ≤ b) {D v a : Nat} (hs : b ^ v * a = D) (ha : a ≠ 0) : v * a + a ≤ D ∧ 2 ^ v ≤ D := by
  have h₁ : v + 1 ≤ b ^ v := Nat.le_trans (Nat.lt_two_pow_self (n := v)) (Nat.pow_le_pow_left hb v)
  have h₂ := Nat.mul_le_mul_right a h₁
  have h₃ := Nat.mul_le_mul (Nat.pow_le_pow_left hb v) (show 1 ≤ a by omega)
  rw [Nat.succ_mul] at h₂
  omega

theorem exp_lt {b : Nat} (hb : 2 ≤ b) {D v a m : Nat} (hs : b ^ v * a = D) (ha : a ≠ 0) (h : D < 2 ^ m) : v < m :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (Nat.lt_of_le_of_lt (size_facts hb hs ha).2 h)

theorem mono {b v a a' : Nat} (hb : 2 ≤ b) (h : a < a') : b ^ v * a < b ^ v * a' :=
  Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega))

/-- The states that are counted; the sequence has only such states. -/
def I₂ (x : Nat × Nat) : Prop := 4 ≤ x.1 ∧ (x.2 = 1 ∨ x.2 = 2)

/-- The exponent, whether the rest is 1, and `r`. -/
def code (x : Nat × Nat) : Nat := 4 * val 3 x.1 + (if part 3 x.1 = 1 then 2 else 0) + (x.2 - 1)

theorem coded : Coded G I₂ (fun x => x.1) code 4 2 where
  inv {x y} h e := by
    unfold I₂ at *
    unfold G at e
    repeat' split at e
    all_goals first | cases e; done | (cases e; refine ⟨by simp only; omega, ?_⟩; first | exact .inl rfl | exact .inr rfl | (simp only; split <;> simp))
  grow {x y m} h e hm := by
    obtain ⟨h, hr⟩ := h
    obtain ⟨hs, ho⟩ := part_spec 3 x.1 (by decide) (by omega)
    have := size_facts (by decide) hs (by omega)
    have := Nat.pow_add 2 m 2
    have := Nat.mul_le_mul_left (val 3 x.1) (show 1 ≤ part 3 x.1 by omega)
    have h3 : 3 ≤ part 3 x.1 → val 3 x.1 * 3 ≤ val 3 x.1 * part 3 x.1 := Nat.mul_le_mul_left _
    unfold G at e
    repeat' split at e
    all_goals first | cases e; done | (cases e; simp only at *; omega)
  code_lt {x m} h hm := by
    obtain ⟨h, hr⟩ := h
    obtain ⟨hs, ho⟩ := part_spec 3 x.1 (by decide) (by omega)
    have := exp_lt (by decide) hs (by omega) hm
    unfold code; split <;> omega
  inj {x x'} h h' e hc := by
    obtain ⟨D, r⟩ := x
    obtain ⟨D', r'⟩ := x'
    obtain ⟨h, hr⟩ := h
    obtain ⟨h', hr'⟩ := h'
    simp only at h hr h' hr'
    obtain ⟨hs, ho⟩ := part_spec 3 D (by decide) (by omega)
    obtain ⟨hs', ho'⟩ := part_spec 3 D' (by decide) (by omega)
    unfold G at e
    unfold code at hc
    simp only at e hc
    have hv : val 3 D = val 3 D' ∧ r = r' := by split at hc <;> split at hc <;> omega
    obtain ⟨hv, rfl⟩ := hv
    rw [← hv] at hs' e hc
    generalize val 3 D = v at *
    generalize part 3 D = a at *
    generalize part 3 D' = a' at *
    rcases Nat.lt_trichotomy a a' with l | l | l
    · have := mono (v := v) (show 2 ≤ 3 by decide) l
      split at hc <;> split at hc <;> first | omega | skip
      all_goals (repeat' split at e)
      all_goals first | cases e; done | omega | (simp only [Option.some.injEq, Prod.mk.injEq] at e; omega)
    · rw [← hs, ← hs', l]
    · have := mono (v := v) (show 2 ≤ 3 by decide) l
      split at hc <;> split at hc <;> first | omega | skip
      all_goals (repeat' split at e)
      all_goals first | cases e; done | omega | (simp only [Option.some.injEq, Prod.mk.injEq] at e; omega)

/-- The iterate `oit` stops when the count says so. -/
theorem stops_of_oit : ∀ R x, oit G (R + 1) (some x) = none → Stops G R x
  | 0, _, h => h
  | R + 1, x, h => by
    cases e : G x with
    | none => exact .inl e
    | some y => exact .inr ⟨y, e, stops_of_oit R y (by rw [oit, show (some x).bind G = some y from e] at h; exact h)⟩

/-- **Few starts halt.**  Fewer than `(4(m + 2R) + 1)^(R + 1)` pairs `(D, r)` with `4 ≤ D < 2^m` and `r = 1` or `2` reach a halting
power of three within `R`
rounds. -/
theorem few_starts (R m : Nat) : ∃ L : List (Nat × Nat), L.length < (4 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ D r, 4 ≤ D → (r = 1 ∨ r = 2) → D < 2 ^ m → oit G (R + 1) (some (D, r)) = none → (D, r) ∈ L := by
  obtain ⟨L, hl, h⟩ := few coded R m
  exact ⟨L, hl, fun D r h0 hr hm ho => h (D, r) ⟨h0, hr⟩ hm (stops_of_oit R _ ho)⟩

#print axioms few_starts

end H86694
