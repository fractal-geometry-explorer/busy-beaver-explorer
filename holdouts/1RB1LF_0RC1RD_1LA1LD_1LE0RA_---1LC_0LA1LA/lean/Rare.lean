import Map
import TM.SubTripleCount

/-!
# Few pairs `(a, c)` halt

The map `mapc` of `Map.lean` subtracts the smaller number from the larger and triples the smaller, with constants that depend on the
parity of `c`.  So it is a map of `TM.SubTripleCount` on the pairs `(c, a)`, with that parity as the tag (`moves`); a halt needs one of two
lines `c - a = const` for each parity.

`rare`: of all pairs with even `a` and `a + c` in `[N, N + 2^k)`, at most `10 · 2^k` halt within `k` rounds.  `runs`: from all others with
`a ≥ 4` and `c ≥ 6` the machine makes at least `k` steps.
-/

namespace H35366.Rare

open TM PairCount SubTripleCount

/-- The rounds that go on, on `(c, a)`; the tag is `true` for odd `c`. -/
def moves : Moves Bool where
  small := ⟨fun o c a => a % 2 = 0 ∧ 4 ≤ a ∧ 6 ≤ c ∧ c % 2 = (if o then 1 else 0) ∧ c ≤ (if o then a - 5 else a + 8),
    fun _ _ _ => inferInstanceAs (Decidable (_ ∧ _)), id, fun o c _ => if o then 3 * c + 6 else 3 * c - 6,
    fun o c a => if o then a - c - 1 else a + 12 - c⟩
  large := ⟨fun o c a => a % 2 = 0 ∧ 4 ≤ a ∧ 6 ≤ c ∧ c % 2 = (if o then 1 else 0) ∧ (if o then a + 1 else a + 14) ≤ c,
    fun _ _ _ => inferInstanceAs (Decidable (_ ∧ _)), not, fun o _ a => if o then 3 * a else 3 * a + 27,
    fun o c a => if o then c - a + 3 else c - a - 10⟩
  apart o a b h := by cases o <;> simp at h ⊢ <;> omega
  small_x o a b a' b' h h' := by cases o <;> simp at h h' ⊢ <;> omega
  small_y o a b a' b' h h' := by cases o <;> simp at h h' ⊢ <;> omega
  large_x o a b a' b' h h' := by cases o <;> simp at h h' ⊢ <;> omega
  large_y o a b a' b' h h' := by cases o <;> simp at h h' ⊢ <;> omega

/-- The halting lines: `c = a + 10 + 2 d` for even `c`, `c + 3 = a + 2 d` for odd `c` (`d = 0, 1`). -/
def line (d : Nat) : G Bool := fun o c a =>
  if a % 2 = 0 ∧ c % 2 = (if o then 1 else 0) ∧ (if o then c + 3 = a + 2 * d else c = a + 10 + 2 * d) then 1 else 0

theorem le01 (p : Prop) [Decidable p] : (if p then 1 else 0) ≤ 1 := by split <;> omega

theorem pos01 {p : Prop} [Decidable p] (h : 0 < (if p then 1 else 0)) : p := by
  split at h
  · assumption
  · omega

theorem ln_line (d : Nat) : Ln 2 2 (line d) where
  st o := ⟨by decide, fun a b => le01 _, fun a b a' b' h h' => by
    replace h := pos01 h
    replace h' := pos01 h'
    cases o <;> simp at h h' <;> exact ⟨((a : Int) - a') / 2, by omega, by omega⟩⟩
  three := by decide

/-- 1 if the map halts within `k` rounds from `(a, c)`, where `c` is odd for `o = true` and even for `o = false`. -/
def halts : Nat → Bool → Nat → Nat → Nat := stops moves fun o c a => line 0 o c a + line 1 o c a

/-- **Few pairs halt.** -/
theorem rare (k N : Nat) : total (halts k false) N (2 ^ k) + total (halts k true) N (2 ^ k) ≤ 10 * 2 ^ k := by
  have h₁ := count moves (ln_line 0) (ln_line 1) false k N (2 ^ k)
  have h₂ := count moves (ln_line 0) (ln_line 1) true k N (2 ^ k)
  unfold halts; omega

/-- **All other pairs run on.** -/
theorem runs : ∀ {k : Nat} {a c : Nat} {o : Bool}, a % 2 = 0 → 4 ≤ a → 6 ≤ c → c % 2 = (if o then 1 else 0) → halts k o c a = 0 →
    ∃ n x, k ≤ n ∧ steps n (K2 a c) = some x
  | 0, _, _, _, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | k + 1, a, c, o, h2, ha, hc, hp, h => by
    unfold halts at h; rw [stops] at h
    split at h
    · cases h
    next h₁ =>
    have go : ∀ a' c' o', mapc a c = .ok a' c' → c' % 2 = (if o' then 1 else 0) → halts k o' c' a' = 0 →
        ∃ n x, k + 1 ≤ n ∧ steps n (K2 a c) = some x := fun a' c' o' e hp' h' => by
      obtain ⟨d₁, d₂, d₃⟩ := mapc_ok_dom e
      obtain ⟨n, hn, s⟩ := round_ok e
      obtain ⟨n', x, hn', s'⟩ := runs d₁ d₂ d₃ hp' h'
      exact ⟨n + n', x, by omega, steps_seq trans s s'⟩
    split at h
    next h₂ =>
      refine go _ _ _ ?_ ?_ h
      · cases o <;> simp [moves] at h₂ hp ⊢ <;> unfold mapc
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
      · cases o <;> simp [moves] at h₂ hp ⊢ <;> omega
    next h₂ =>
    split at h
    next h₃ =>
      refine go _ _ _ ?_ ?_ h
      · cases o <;> simp [moves] at h₃ hp ⊢ <;> unfold mapc
        · rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · cases o <;> simp [moves] at h₃ hp ⊢ <;> omega
    next h₃ =>
      exfalso
      apply h₁
      cases o <;> simp [moves, line] at h₂ h₃ hp ⊢ <;> (repeat' split) <;> omega

#print axioms rare
#print axioms runs

end H35366.Rare
