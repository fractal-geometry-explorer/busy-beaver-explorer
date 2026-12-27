import Stack

/-!
# The run of 1RB1LD_0RC1RC_1RD0RE_0LA0LF_0RF---_1RA1LA from blank tape, whole rounds at a time

`rounds k n ws` makes `k` rounds with the proved round of `Round.lean`.  The body then has `n'` units, and a run needs more steps
than there are cells between its start and any cell it has written, so `n'` bounds the number of steps from below.
-/

namespace H179721
namespace Rd

open TM

def rounds : Nat → Nat → List Nat → Option (Nat × List Nat)
  | 0, n, ws => some (n, ws)
  | k + 1, n, ws =>
    let r := n % 8 + 8 * ((cells ws).length / 16)   -- a longer body for a longer zone
    if n < N + r then none else
    match (round true ws r).val with
    | .inr (u, a) => rounds k (a + 12 * ((n - N - r) / 8)) u
    | .inl _ => none

theorem rounds_ok : ∀ (k n : Nat) (ws : List Nat) (n' : Nat) (ws' : List Nat), rounds k n ws = some (n', ws') →
    ∃ t, steps t (start n (app (cells ws) blank)) = some (start n' (app (cells ws') blank))
  | 0, n, ws, n', ws', h => by
    simp only [rounds, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨0, rfl⟩
  | k + 1, n, ws, n', ws', h => by
    unfold rounds at h
    simp only at h
    generalize hr : n % 8 + 8 * ((cells ws).length / 16) = r at h
    by_cases hn : n < N + r
    · rw [ite_eq_left hn] at h; cases h
    rw [ite_eq_right hn] at h
    cases e : (round true ws r).val with
    | inl w => rw [e] at h; cases h
    | inr p =>
      obtain ⟨u, a⟩ := p
      rw [e] at h
      obtain ⟨t, _, ht⟩ := round_ok e ((n - N - r) / 8) blank (fun _ => rfl)
      rw [show N + r + 8 * ((n - N - r) / 8) = n by simp only [N] at *; omega] at ht
      obtain ⟨t', ht'⟩ := rounds_ok k _ _ _ _ h
      exact ⟨t + t', steps_seq trans ht ht'⟩

/-- After `t` steps the cells `t` and more to the left of the head and beyond are blank. -/
theorem far_blank : ∀ (t : Nat) (c c' : Config) (d : Nat), (∀ k, d ≤ k → c.l k = false) → steps t c = some c' →
    ∀ k, d + t ≤ k → c'.l k = false
  | 0, c, c', d, h, hs => by
    simp only [TM.steps_zero, Option.some.injEq] at hs; subst hs; exact h
  | t + 1, c, c', d, h, hs => by
    cases e : step c with
    | none =>
      have := steps_halt trans (a := 0) rfl e t
      rw [show 0 + (t + 1) = t + 1 by omega] at this
      rw [show steps (t + 1) c = none from this] at hs; cases hs
    | some c₁ =>
      have h1 : steps t c₁ = some c' := (steps_succ_of_step trans t e).symm.trans hs
      have h2 : ∀ k, d + 1 ≤ k → c₁.l k = false := by
        intro k hk
        obtain ⟨l, r, s⟩ := c
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        unfold step TM.step at e
        cases e' : trans s (r 0) with
        | none => simp only [e'] at e; cases e
        | some v =>
          obtain ⟨w, m, q⟩ := v
          simp only [e'] at e
          cases m <;> (simp only [Option.some.injEq] at e; subst e)
          · exact h (j + 2) (by omega)
          · exact h j (by omega)
      intro k hk
      exact far_blank t c₁ c' (d + 1) h2 h1 k (by omega)

theorem rep_U : ∀ (n : Nat) (L : Tape), rep (n + 1) U L (3 * n + 1) = true
  | 0, _ => rfl
  | n + 1, L => rep_U n L

theorem units_le {t n : Nat} {Z : Tape} (h : steps t init = some (start (n + 1) Z)) : n < t := by
  rcases Nat.lt_or_ge n t with h1 | h1
  · exact h1
  · have := far_blank t init _ 0 (fun _ _ => rfl) h (3 * n + 3) (by omega)
    exact absurd ((rep_U n Z).symm.trans this) (by decide)

/-- `k` rounds end with at least `2 ^ b` units. -/
def longOk (k b : Nat) : Bool :=
  firstOk 375088 && match rounds k 178 ws₀ with
    | some (n, _) => decide (2 ^ b + 1 ≤ n)
    | none => false

theorem long_run {k b : Nat} (h : longOk k b = true) : ∃ c, steps (2 ^ b) init = some c := by
  unfold longOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  split at h2
  case h_2 => cases h2
  rename_i n ws e
  simp only [decide_eq_true_eq] at h2
  obtain ⟨t, ht⟩ := rounds_ok _ _ _ _ _ e
  obtain ⟨K, h0⟩ : ∃ K, steps K init = some (start 178 (app (cells ws₀) blank)) := ⟨_, first h1⟩
  have ht' := steps_seq trans h0 ht
  have hb := Nat.two_pow_pos b
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hlt := units_le ht'
  obtain ⟨d, hd⟩ : ∃ d, K + t = 2 ^ b + d := ⟨K + t - 2 ^ b, by omega⟩
  rw [hd] at ht'
  exact steps_le trans ht'

/-- 200 rounds, evaluated without compiled code. -/
theorem long_200 : ∃ c, steps (2 ^ 120) init = some c := long_run (k := 200) (by native_decide)

end Rd
end H179721
