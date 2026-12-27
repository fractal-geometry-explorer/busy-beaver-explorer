import Doucette
import TM.FewStarts

/-!
# 1RB0RF_1RC1RF_1LD0LE_---1LC_1RA1LE_1LC1RB: few starts reach a halting power

The sequence is `D -> D + a/2 + v + 2` for `D = 2^v a` with `a` odd (another rule for `a = 3` with `v` even), and `D = 2^v` halts.
So a term can be found again from the next one and a small code (mostly the exponent `v`), and terms below `2^m` have `v < m`.
`TM.FewStarts` turns this into a count: `few_starts` bounds how many of the starts below `2^m` halt within `R` rounds, by a power of a
number not much larger than `m`.
-/

namespace H144815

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

/-- The exponent, and whether the rest is 3. -/
def code (D : Nat) : Nat := 2 * val 2 D + if part 2 D = 3 then 1 else 0

theorem coded : Coded G (fun D => D ≠ 0) (fun D => D) code 2 2 where
  inv {D D'} h e := by have := G_ge D D' e; omega
  grow {D D' m} h e hm := by
    obtain ⟨hs, ho⟩ := part_spec 2 D (Nat.le_refl 2) h
    have := size_facts (Nat.le_refl 2) hs (by omega)
    have := Nat.pow_add 2 m 2
    unfold G at e; split at e
    · cases e
    · have := Nat.mul_le_mul_left (val 2 D) (show 3 ≤ part 2 D by omega)
      split at e <;> cases e <;> (try simp only at *) <;> omega
  code_lt {D m} h hm := by
    obtain ⟨hs, ho⟩ := part_spec 2 D (Nat.le_refl 2) h
    have := exp_lt (Nat.le_refl 2) hs (by omega) hm
    unfold code; split <;> omega
  inj {D D'} h h' e hc := by
    obtain ⟨hs, ho⟩ := part_spec 2 D (Nat.le_refl 2) h
    obtain ⟨hs', ho'⟩ := part_spec 2 D' (Nat.le_refl 2) h'
    unfold G at e
    unfold code at hc
    have hv : val 2 D = val 2 D' := by split at hc <;> split at hc <;> omega
    rw [← hv] at hs' e hc
    generalize val 2 D = v at *
    generalize part 2 D = a at *
    generalize part 2 D' = a' at *
    rcases Nat.lt_trichotomy a a' with l | l | l
    · have := mono (v := v) (Nat.le_refl 2) l
      split at hc <;> split at hc <;> first | omega | skip
      all_goals (repeat' split at e)
      all_goals first | cases e; done | omega | (simp only [Option.some.injEq] at e; omega)
    · rw [← hs, ← hs', l]
    · have := mono (v := v) (Nat.le_refl 2) l
      split at hc <;> split at hc <;> first | omega | skip
      all_goals (repeat' split at e)
      all_goals first | cases e; done | omega | (simp only [Option.some.injEq] at e; omega)

/-- The iterate `oit` stops when the count says so. -/
theorem stops_of_oit : ∀ R x, oit G (R + 1) (some x) = none → Stops G R x
  | 0, _, h => h
  | R + 1, x, h => by
    cases e : G x with
    | none => exact .inl e
    | some y => exact .inr ⟨y, e, stops_of_oit R y (by rw [oit, show (some x).bind G = some y from e] at h; exact h)⟩

/-- **Few starts halt.**  Fewer than `(2(m + 2R) + 1)^(R + 1)` numbers below `2^m` reach a power of two within `R` rounds. -/
theorem few_starts (R m : Nat) : ∃ L : List Nat, L.length < (2 * (m + 2 * R) + 1) ^ (R + 1) ∧
    ∀ D, D ≠ 0 → D < 2 ^ m → oit G (R + 1) (some D) = none → D ∈ L := by
  obtain ⟨L, hl, h⟩ := few coded R m
  exact ⟨L, hl, fun D h0 hm ho => h D h0 hm (stops_of_oit R D ho)⟩

#print axioms few_starts

end H144815
