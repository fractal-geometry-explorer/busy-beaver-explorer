import ClosedMap

/-!
# 1RB0LF_1LC1RA_0RE0RD_---1LE_1LF1RC_1LC1LA: few block lengths lead to a halt

The reset map `G` sends the length `t` of a solid block `1^t A>` to the length of the next one, and the machine halts at
`t = 2^(s+3) - 2s - 11`.  Apart from the restarts, one for each `s`, a length has at most two lengths before it, an even one and an odd one
(`even_inj`, `odd_inj`): an odd length that stops in round `s` goes to a length between `3·2^(s+2) - 7` and `4·2^(s+2) - 7`, and
these ranges do not overlap for different `s`.

So at most `2 (m + 2R) (2^(R+1) - 1)` of the lengths below `2^m` halt within `R + 1` resets (`few`), and from all others the machine
runs on for more than `R` steps (`few_halt`).
-/

namespace H165234

open TM

/-- The round in which the reset of an odd block stops. -/
def rd (t : Nat) : Nat := stop ((t + 11) / 2)

/-- Halts and restarts: two lengths for each round. -/
def Special (t : Nat) : Prop := t + 2 * rd t + 11 = 2 ^ (rd t + 3) ∨ t + 2 * rd t + 15 = 2 ^ (rd t + 4)

theorem rd_spec {t : Nat} (ht : 6 ≤ t) (ho : t % 2 = 1) :
    (t + 11) / 2 + rd t + 2 ≤ 2 * 2 ^ (rd t + 2) ∧ 2 ^ (rd t + 2) ≤ (t + 11) / 2 + rd t ∧ rd t + 1 ≤ 2 ^ rd t ∧
      2 ^ (rd t + 2) = 4 * 2 ^ rd t := by
  obtain ⟨h₁, h₂⟩ := stop_spec (e := (t + 11) / 2) (by omega)
  have e : 2 ^ (rd t + 2) = 4 * 2 ^ rd t := by rw [Nat.pow_add]; omega
  unfold rd at *
  rw [Nat.pow_succ 2 (stop ((t + 11) / 2) + 2)] at h₁
  refine ⟨by omega, ?_, two_pow_gt _, e⟩
  cases hs : stop ((t + 11) / 2) with
  | zero => simp only [Nat.zero_add]; omega
  | succ s => have := h₂ s (by omega); rw [show s + 1 + 2 = s + 3 by omega]; omega

/-- An odd length that is not special goes to `P + 2 B - 7`, or two more if `P` is odd. -/
theorem G_odd {t : Nat} (ht : 6 ≤ t) (ho : t % 2 = 1) (h : ¬ Special t) :
    G t = some ((t + 11) / 2 + rd t + 2 * 2 ^ (rd t + 2) - 7 + 2 * (((t + 11) / 2 + rd t) % 2)) ∧
      2 ^ (rd t + 2) + 1 ≤ (t + 11) / 2 + rd t ∧ (t + 11) / 2 + rd t + 3 ≤ 2 * 2 ^ (rd t + 2) := by
  obtain ⟨h₁, h₂, -, -⟩ := rd_spec ht ho
  unfold Special at h
  rw [Nat.pow_succ 2 (rd t + 2), show rd t + 4 = rd t + 2 + 2 by omega, Nat.pow_add 2 (rd t + 2) 2] at h
  have a : ¬ (t + 11) / 2 + rd t = 2 ^ (rd t + 2) := by omega
  have b : ¬ (t + 11) / 2 + rd t + 2 = 2 * 2 ^ (rd t + 2) := by omega
  refine ⟨?_, by omega, by omega⟩
  unfold G
  rw [ite_eq_right (by omega)]
  show (if (t + 11) / 2 + rd t = 2 ^ (rd t + 2) then none else _) = _
  rw [ite_eq_right a]
  show (if (t + 11) / 2 + rd t + 2 = 2 * 2 ^ (rd t + 2) then _ else _) = _
  rw [ite_eq_right b]
  rfl

theorem even_inj {t t' y : Nat} (h : t % 2 = 0) (h' : t' % 2 = 0) (e : G t = some y) (e' : G t' = some y) : t = t' := by
  unfold G at e e'
  rw [ite_eq_left h, Option.some.injEq] at e
  rw [ite_eq_left h', Option.some.injEq] at e'
  omega

/-- **Two odd lengths that are not special have different next lengths.** -/
theorem odd_inj {t t' y : Nat} (ht : 6 ≤ t) (ht' : 6 ≤ t') (h : t % 2 = 1) (h' : t' % 2 = 1) (hs : ¬ Special t) (hs' : ¬ Special t')
    (e : G t = some y) (e' : G t' = some y) : t = t' := by
  obtain ⟨g, a, b⟩ := G_odd ht h hs
  obtain ⟨g', a', b'⟩ := G_odd ht' h' hs'
  rw [g, Option.some.injEq] at e
  rw [g', Option.some.injEq] at e'
  have key : ∀ {s s' : Nat}, s < s' → 2 * 2 ^ (s + 2) ≤ 2 ^ (s' + 2) := fun {s s'} l => by
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show s + 2 + 1 ≤ s' + 2 by omega)
    rw [Nat.pow_succ] at this; omega
  have one : ∀ s : Nat, 4 ≤ 2 ^ (s + 2) := fun s => by
    rw [Nat.pow_add]; have := Nat.pow_pos (n := s) (show 0 < 2 by decide); omega
  have := one (rd t)
  have := one (rd t')
  rcases Nat.lt_trichotomy (rd t) (rd t') with l | l | l
  · have := key l; omega
  · rw [l] at e a b; omega
  · have := key l; omega

/-- A reset makes the block less than four times longer. -/
theorem G_lt {t y : Nat} (ht : 6 ≤ t) (hs : t % 2 = 1 → ¬ Special t) (e : G t = some y) : y < 4 * t := by
  by_cases ho : t % 2 = 1
  · obtain ⟨g, a, b⟩ := G_odd ht ho (hs ho)
    obtain ⟨-, -, c, d⟩ := rd_spec ht ho
    rw [g, Option.some.injEq] at e
    omega
  · unfold G at e
    rw [ite_eq_left (by omega), Option.some.injEq] at e
    omega

theorem rd_lt {t m : Nat} (ht : 6 ≤ t) (ho : t % 2 = 1) (h : t < 2 ^ m) : rd t < m := by
  obtain ⟨-, a, c, d⟩ := rd_spec ht ho
  refine (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 ?_
  omega

/-- The one length of a kind with a given next length, if there is one. -/
noncomputable def back (K : Nat → Prop) (y : Nat) : Nat := open Classical in if h : ∃ t, K t ∧ G t = some y then h.choose else 0

theorem back_eq {K : Nat → Prop} {t y : Nat} (inj : ∀ t t', K t → K t' → G t = some y → G t' = some y → t = t') (h : K t)
    (e : G t = some y) : back K y = t := by
  have h' : ∃ t, K t ∧ G t = some y := ⟨t, h, e⟩
  unfold back; rw [dite_eq_left h']
  exact inj _ _ h'.choose_spec.1 h h'.choose_spec.2 e

/-- The halts and restarts below `2^m`. -/
def specials (m : Nat) : List Nat := (List.range m).map (fun s => 2 ^ (s + 3) - 2 * s - 11) ++ (List.range m).map fun s => 2 ^ (s + 4) - 2 * s - 15

theorem mem_specials {t m : Nat} (ht : 6 ≤ t) (ho : t % 2 = 1) (h : t < 2 ^ m) (hs : Special t) : t ∈ specials m := by
  have := rd_lt ht ho h
  unfold specials
  rcases hs with hs | hs
  · exact List.mem_append_left _ (List.mem_map.2 ⟨rd t, List.mem_range.2 this, by omega⟩)
  · exact List.mem_append_right _ (List.mem_map.2 ⟨rd t, List.mem_range.2 this, by omega⟩)

/-- **Few lengths halt.**  At most `2 (m + 2R) (2^(R+1) - 1)` lengths `t < 2^m` halt within `R + 1` resets. -/
theorem few : ∀ R m, ∃ L : List Nat, L.length ≤ 2 * (m + 2 * R) * (2 ^ (R + 1) - 1) ∧
    ∀ t, 6 ≤ t → t < 2 ^ m → iterG (R + 1) t = none → t ∈ L
  | 0, m => by
    refine ⟨specials m, by simp [specials]; omega, fun t ht hm h => ?_⟩
    have hG : G t = none := by
      simp only [iterG] at h
      split at h
      · cases h
      · assumption
    by_cases ho : t % 2 = 1
    · by_cases hs : Special t
      · exact mem_specials ht ho hm hs
      · rw [(G_odd ht ho hs).1] at hG; cases hG
    · unfold G at hG; rw [ite_eq_left (by omega)] at hG; cases hG
  | R + 1, m => by
    obtain ⟨L, hl, hL⟩ := few R (m + 2)
    let K₀ : Nat → Prop := fun t => t % 2 = 0
    let K₁ : Nat → Prop := fun t => 6 ≤ t ∧ t % 2 = 1 ∧ ¬ Special t
    refine ⟨specials m ++ (L.map (back K₀) ++ L.map (back K₁)), ?_, fun t ht hm h => ?_⟩
    · have e : (specials m).length = 2 * m := by simp [specials]; omega
      rw [List.length_append, List.length_append, List.length_map, List.length_map, e]
      have p := Nat.pow_pos (n := R + 1) (show 0 < 2 by decide)
      rw [show m + 2 + 2 * R = m + 2 * (R + 1) by omega] at hl
      rw [Nat.pow_succ 2 (R + 1), show 2 ^ (R + 1) * 2 - 1 = 2 * (2 ^ (R + 1) - 1) + 1 by omega, Nat.mul_succ]
      have q : 2 * (m + 2 * (R + 1)) * (2 * (2 ^ (R + 1) - 1)) = 2 * (2 * (m + 2 * (R + 1)) * (2 ^ (R + 1) - 1)) := Nat.mul_left_comm ..
      omega
    · by_cases hs : t % 2 = 1 ∧ Special t
      · exact List.mem_append_left _ (mem_specials ht hs.1 hm hs.2)
      · refine List.mem_append_right _ ?_
        have hs' : t % 2 = 1 → ¬ Special t := fun a b => hs ⟨a, b⟩
        have hy : ∃ y, G t = some y := by
          by_cases ho : t % 2 = 1
          · exact ⟨_, (G_odd ht ho (hs' ho)).1⟩
          · unfold G; rw [ite_eq_left (by omega)]; exact ⟨_, rfl⟩
        obtain ⟨y, e⟩ := hy
        have h₁ := G_grows ht e
        have h₂ := G_lt ht hs' e
        rw [iterG, e] at h
        have mem := hL y (by omega) (by rw [Nat.pow_add]; omega) h
        by_cases ho : t % 2 = 1
        · refine List.mem_append_right _ (List.mem_map.2 ⟨y, mem, ?_⟩)
          exact back_eq (K := K₁) (fun a b ha hb => odd_inj ha.1 hb.1 ha.2.1 hb.2.1 ha.2.2 hb.2.2) ⟨ht, ho, hs' ho⟩ e
        · refine List.mem_append_left _ (List.mem_map.2 ⟨y, mem, ?_⟩)
          exact back_eq (K := K₀) (fun a b ha hb => even_inj ha hb) (show t % 2 = 0 by omega) e

/-- **From all other blocks the machine runs on**, for `R + 1` resets and so for more than `R` steps. -/
theorem few_halt (R m : Nat) : ∃ L : List Nat, L.length ≤ 2 * (m + 2 * R) * (2 ^ (R + 1) - 1) ∧
    ∀ t, 6 ≤ t → t < 2 ^ m → t ∉ L → ∃ k t', R < k ∧ steps k (Zc t) = some (Zc t') := by
  obtain ⟨L, hl, hL⟩ := few R m
  refine ⟨L, hl, fun t ht hm hn => ?_⟩
  cases e : iterG (R + 1) t with
  | none => exact (hn (hL t ht hm e)).elim
  | some t' =>
    obtain ⟨k, hk, h, -⟩ := iterG_reach (R + 1) t t' ht e
    exact ⟨k, t', hk, h⟩

#print axioms few
#print axioms few_halt

end H165234
