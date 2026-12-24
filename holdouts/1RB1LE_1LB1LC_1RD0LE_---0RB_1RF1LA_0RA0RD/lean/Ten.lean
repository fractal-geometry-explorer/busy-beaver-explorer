import OneCase

/-!
# The halt goes through `E false 10 b c`

`halts_iff_E1` (OneCase.lean) says the machine halts iff DeepMind's map reaches `E true 1 b c`.  Walking that
state back: it can only follow `F_even 2 1`, which can only follow `F_even 1 3`, which can only follow
`F_even 0 5`, which can only follow `E false 10 b c`; every other way in is ruled out by an invariant of the
orbit (`Good2`).  So the machine halts from blank tape if and only if the orbit reaches a state `E false 10 b c`
(`halts_iff_Ef10`), the tape `0^∞ E> 0 1^10 0 1^b 0 1^c 0^∞`.
-/

set_option autoImplicit false

namespace H25239

open DM

/-- A sharper invariant of the orbit than `Good`. -/
def Good2 : State → Prop
  | .E false a _ _ => a % 2 = 0 ∧ 2 ≤ a
  | .E true a _ _ => 1 ≤ a ∧ (a % 2 = 1 ∨ 7 ≤ a)
  | .F_even d k b c =>
      (k = 0 → 1 ≤ d ∧ (d = 1 → 3 ≤ b) ∧ (2 ≤ b ∨ (b = 0 ∧ c ≠ 1))) ∧ (k = 1 → d = 1 → 3 ≤ b)

/-- The states on the way from `E false 10 b c` to the halt. -/
def Doomed : State → Prop
  | .E false _ _ _ => False
  | .E true a _ _ => a = 1
  | .F_even d k _ _ => (d = 0 ∧ k = 5) ∨ (d = 1 ∧ k = 3) ∨ (d = 2 ∧ k = 1)

def IsEf10 : State → Prop
  | .E false a _ _ => a = 10
  | _ => False

theorem mkE_cases (m b c : Nat) :
    (m % 2 = 0 ∧ mkE m b c = .E false m b c) ∨ (m % 2 = 1 ∧ mkE m b c = .E true m b c) := by
  rcases Nat.mod_two_eq_zero_or_one m with h | h
  · exact Or.inl ⟨h, by simp [mkE, h]⟩
  · exact Or.inr ⟨h, by simp [mkE, h]⟩

theorem good2_mkE {m : Nat} (b c : Nat) (h : m % 2 = 1 ∨ 2 ≤ m) : Good2 (mkE m b c) := by
  rcases mkE_cases m b c with ⟨h0, e⟩ | ⟨h1, e⟩ <;> rw [e] <;> simp only [Good2] <;> omega

theorem doomed_mkE {m b c : Nat} (h : Doomed (mkE m b c)) : m = 1 := by
  rcases mkE_cases m b c with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at h <;> simp only [Doomed] at h
  exact h

theorem good2_F {d k b c : Nat}
    (h : (k = 0 → 1 ≤ d ∧ (d = 1 → 3 ≤ b) ∧ (2 ≤ b ∨ (b = 0 ∧ c ≠ 1))) ∧ (k = 1 → d = 1 → 3 ≤ b)) :
    Good2 (.F_even d k b c) := h
theorem good2_Et {a b c : Nat} (h : 1 ≤ a ∧ (a % 2 = 1 ∨ 7 ≤ a)) : Good2 (.E true a b c) := h
theorem doomed_F {d k b c : Nat} (h : Doomed (.F_even d k b c)) :
    (d = 0 ∧ k = 5) ∨ (d = 1 ∧ k = 3) ∨ (d = 2 ∧ k = 1) := h
theorem doomed_Et {a b c : Nat} (h : Doomed (.E true a b c)) : a = 1 := h

macro "good2" : tactic =>
  `(tactic| first
    | exact good2_F (by omega)
    | exact good2_Et (by omega)
    | exact good2_mkE _ _ (by omega))

/-- Closes a goal from `h : Doomed t` for an explicit `t` when the numbers contradict it. -/
macro "doom" h:ident : tactic =>
  `(tactic| first
    | (have := doomed_mkE $h; omega)
    | (have := doomed_F $h; omega)
    | (have := doomed_Et $h; omega))

theorem enterF_d0_good2 {a b c : Nat} {t : State} (ha : a % 2 = 0 ∧ 2 ≤ a) (e : enterF_d0 a b c = some t) :
    Good2 t ∧ (Doomed t → a = 10) := by
  simp only [enterF_d0, ha.1, ite_true] at e
  cases e
  exact ⟨by good2, fun h => by doom h⟩

theorem enterF_d1_good2 {a b c : Nat} {t : State} (ha : 1 ≤ a ∧ (a % 2 = 1 ∨ 7 ≤ a))
    (e : enterF_d1 a b c = some t) : Good2 t ∧ ¬ Doomed t := by
  simp only [enterF_d1] at e
  repeat' split at e
  all_goals (cases e <;> exact ⟨by good2, fun h => by doom h⟩)

theorem enterF_c0_good2 {d a b : Nat} {t : State} (hd : 2 ≤ d) (ha : 2 ≤ a) (h2 : d = 2 → 3 ≤ a)
    (e : enterF_c0 d a b = some t) : Good2 t ∧ ¬ Doomed t := by
  simp only [enterF_c0] at e
  repeat' split at e
  all_goals (cases e <;> exact ⟨by good2, fun h => by doom h⟩)

/-- One step: `Good2` is kept, and a doomed state can only follow a doomed state or `E false 10 b c`. -/
theorem next_good2 : ∀ (s t : State), Good2 s → next s = some t → Good2 t ∧ (Doomed t → Doomed s ∨ IsEf10 s)
  | .E false a b c, t, h, e => by
      have := enterF_d0_good2 h (by simpa only [next] using e)
      exact ⟨this.1, fun hd => Or.inr (this.2 hd)⟩
  | .E true 0 _ _, _, h, _ => absurd h.1 (by omega)
  | .E true (a + 1) b c, t, h, e => by
      have := enterF_d1_good2 h (by simpa only [next] using e)
      exact ⟨this.1, fun hd => absurd hd this.2⟩
  | .F_even d 0 0 0, t, h, e => by
      have h0 := h.1 rfl
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => by doom hd⟩
  | .F_even d 0 0 (c + 1), t, h, e => by
      have h0 := h.1 rfl
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => by doom hd⟩
  | .F_even d 0 (b + 1) c, t, h, e => by
      have h0 := h.1 rfl
      have := enterF_c0_good2 (d := d + 1) (a := b + 1) (b := c) (by omega) (by omega) (by omega)
        (by simpa only [next] using e)
      exact ⟨this.1, fun hd => absurd hd this.2⟩
  | .F_even 0 1 b c, t, _, e => by
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => by doom hd⟩
  | .F_even 1 1 b c, t, h, e => by
      have h1 := h.2 rfl rfl
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => by doom hd⟩
  | .F_even (d + 2) 1 b c, t, _, e => by
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => Or.inl (by have := doomed_mkE hd; show _ ∨ _ ∨ _; omega)⟩
  | .F_even d (k + 2) b c, t, _, e => by
      simp only [next] at e; cases e
      exact ⟨by good2, fun hd => Or.inl (by have := doomed_F hd; show _ ∨ _ ∨ _; omega)⟩

theorem start_good2 : Good2 start := good2_Et (a := 3) (by omega)

theorem orbit_good2 : ∀ (n : Nat) (s : State), DM.orbit n = some s → Good2 s
  | 0, s, h => by simp only [DM.orbit] at h; cases h; exact start_good2
  | n + 1, s, h => by
      simp only [DM.orbit] at h
      cases hn : DM.orbit n with
      | none => rw [hn] at h; exact absurd h (by simp)
      | some u => rw [hn] at h; exact (next_good2 u s (orbit_good2 n u hn) h).1

/-- A doomed state of the orbit comes after a state `E false 10 b c`. -/
theorem doomed_back : ∀ (n : Nat) (s : State), DM.orbit n = some s → Doomed s →
    ∃ m b c, DM.orbit m = some (.E false 10 b c)
  | 0, s, h, hd => by simp only [DM.orbit] at h; cases h; have h3 : (3 : Nat) = 1 := hd; omega
  | n + 1, s, h, hd => by
      simp only [DM.orbit] at h
      cases hn : DM.orbit n with
      | none => rw [hn] at h; exact absurd h (by simp)
      | some u =>
          rw [hn] at h
          rcases (next_good2 u s (orbit_good2 n u hn) h).2 hd with hu | hu
          · exact doomed_back n u hn hu
          · match u, hu, hn with
            | .E false a b c, ha, hn =>
                have ha' : a = 10 := ha
                exact ⟨n, b, c, by rw [hn, ha']⟩

/-- **The halt goes through `E false 10 b c`.**  The machine halts from blank tape if and only if the orbit of
DeepMind's map reaches a state `E false 10 b c`. -/
theorem halts_iff_Ef10 : HaltsFromBlank ↔ ∃ n b c, DM.orbit n = some (.E false 10 b c) := by
  rw [halts_iff_E1]
  constructor
  · rintro ⟨n, b, c, h⟩
    exact doomed_back n _ h (show (1 : Nat) = 1 from rfl)
  · rintro ⟨n, b, c, h⟩
    exact ⟨n + 4, b + 10, c, by simp [DM.orbit, h, next, enterF_d0, mkE]⟩

end H25239
