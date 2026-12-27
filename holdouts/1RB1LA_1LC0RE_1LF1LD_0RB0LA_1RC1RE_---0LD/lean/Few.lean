import Collatz
import TM.FewStarts

/-!
# 1RB1LA_1LC0RE_1LF1LD_0RB0LA_1RC1RE_---0LD: few starts reach a halting power

Doucette's map is `F D = D + v + 3·(a/2)` for `D = 2^v a` with `a` odd, and `D = 2^v` halts.
So a term can be found again from the next one and a small code (mostly the exponent `v`), and terms below `2^m` have `v < m`.
`TM.FewStarts` turns this into a count: `few_starts` bounds how many of the starts below `2^m` halt within `R` rounds, by a power of a
number not much larger than `m`.
-/

namespace H101957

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

/-- `F` as a map that stops at the powers of two. -/
def G (D : Nat) : Option Nat := if odd D = 1 then none else some (F D)

/-- `R` rounds of `F`. -/
def Fr : Nat → Nat → Nat
  | 0, D => D
  | R + 1, D => Fr R (F D)

theorem coded : Coded G (fun D => D ≠ 0) (fun D => D) v2 1 2 where
  inv {D D'} h e := by
    unfold G at e; split at e
    · cases e
    · cases e; have := F_ge D; omega
  grow {D D' m} h e hm := by
    obtain ⟨hs, ho⟩ := odd_spec D h
    have := size_facts (Nat.le_refl 2) hs (by omega)
    have := Nat.pow_add 2 m 2
    unfold G at e; split at e
    · cases e
    · cases e
      have := Nat.mul_le_mul_left (v2 D) (show 1 ≤ odd D by omega)
      show F D < _; unfold F; omega
  code_lt {D m} h hm := by
    obtain ⟨hs, ho⟩ := odd_spec D h
    have := exp_lt (Nat.le_refl 2) hs (by omega) hm
    omega
  inj {D D'} h h' e hc := by
    obtain ⟨hs, ho⟩ := odd_spec D h
    obtain ⟨hs', ho'⟩ := odd_spec D' h'
    unfold G F at e
    rw [← hc] at hs' e
    generalize v2 D = v at *
    generalize odd D = a at *
    generalize odd D' = a' at *
    rcases Nat.lt_trichotomy a a' with l | l | l
    · have := mono (v := v) (Nat.le_refl 2) l
      split at e <;> split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> omega
    · rw [← hs, ← hs', l]
    · have := mono (v := v) (Nat.le_refl 2) l
      split at e <;> split at e <;> simp only [Option.some.injEq, reduceCtorEq] at e <;> omega

theorem stops_of_odd : ∀ R D i, i ≤ R → odd (Fr i D) = 1 → Stops G R D
  | 0, D, i, hi, h => by
    obtain rfl : i = 0 := by omega
    show G D = none
    unfold G; exact ite_eq_left h
  | R + 1, D, i, hi, h => by
    by_cases h1 : odd D = 1
    · exact .inl (by unfold G; exact ite_eq_left h1)
    · cases i with
      | zero => exact (h1 h).elim
      | succ i => exact .inr ⟨F D, by unfold G; exact ite_eq_right h1, stops_of_odd R (F D) i (by omega) h⟩

/-- **Few starts halt.**  Fewer than `(m + 2R + 1)^(R + 1)` numbers below `2^m` reach a power of two within `R` rounds. -/
theorem few_starts (R m : Nat) : ∃ L : List Nat, L.length < (1 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ D, D ≠ 0 → D < 2 ^ m → (∃ i, i ≤ R ∧ odd (Fr i D) = 1) → D ∈ L := by
  obtain ⟨L, hl, h⟩ := few coded R m
  exact ⟨L, hl, fun D h0 hm ⟨i, hi, ho⟩ => h D h0 hm (stops_of_odd R D i hi ho)⟩

#print axioms few_starts

end H101957
