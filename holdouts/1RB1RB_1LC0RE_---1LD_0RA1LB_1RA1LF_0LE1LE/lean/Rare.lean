import Round
import TM.SubTripleCount

/-!
# Few pairs `(i, j)` halt

The rounds `next` of `Round.lean` are those of 1RB1RC_1LC1LC_1RE0LD_1LB1RF_---1RA_0RD1RD with `u = j` and `v = i`
(`TM.SubTripleCount.halts`), except that this machine never shows a round start with `v = 0`: there it either goes on to the round start
after it, or it shows `(1, w)` in place of `(w, 0)`, which has the same next round (`same`).

`rare`: of all pairs with `i + j` in `[N, N + 2^k)`, at most `8 · 2^k` halt within `k` of those rounds.  `runs`: from all others the
machine makes at least `k / 2` rounds without a halt.
-/

namespace H159080.Rare

open TM PairCount SubTripleCount

/-- **Few pairs halt** (`p.1` is `j`, `p.2` is `i`). -/
theorem rare (J : Bool) (k N : Nat) : total (halts k J) N (2 ^ k) ≤ 8 * 2 ^ k := twin_rare J k N

/-- `(w, 0)` with flag 1 and `(1, w)` with flag 0 have the same next round. -/
theorem same : ∀ (k w : Nat), 3 ≤ w → halts k true w 0 = halts k false 1 w
  | 0, _, _ => rfl
  | k + 1, w, h => by
    have a := halts_succ k true w 0
    have b := halts_succ k false 1 w
    rw [ite_eq_right (by omega), ite_eq_right (by omega)] at a
    rw [ite_eq_right (by omega), ite_eq_left (by omega)] at b
    rw [a, b]; rfl

/-- The round after a round start with `v = 0`. -/
theorem skip (k w : Nat) (F : Bool) (h : 3 ≤ w) :
    halts (k + 1) F w 0 = halts k (!F) (if F then 5 else 3) (w - 2) := by
  rw [halts_succ, ite_eq_right (by omega), ite_eq_right (by omega)]; simp

/-- **All other pairs run on.** -/
theorem runs (k : Nat) : ∀ {i j : Nat} {J : Bool}, Valid i j J → halts k J j i = 0 →
    ∃ n x, k ≤ 2 * n ∧ steps n (Rc i j J) = some x := by
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i j J hv h
  match k, ih, h with
  | 0, _, _ => exact ⟨0, _, Nat.le_refl _, rfl⟩
  | 1, _, h =>
    have r := round_ok i j J hv
    unfold RoundOk at r
    cases e : next i j J with
    | none =>
      exfalso
      rw [halts_succ] at h; unfold next at e
      repeat' (split at e)
      all_goals first | (split at h <;> omega) | cases e
    | some s =>
      rw [e] at r
      obtain ⟨⟨n, hn, s⟩, _⟩ := r
      exact ⟨n, _, by omega, s⟩
  | k + 2, ih, h =>
    have r := round_ok i j J hv
    obtain ⟨hi, hj, hJ⟩ := hv
    unfold RoundOk at r
    have go : ∀ i' j' J' k', next i j J = some (i', j', J') → k ≤ k' → k' < k + 2 → halts k' J' j' i' = 0 →
        ∃ n x, k + 2 ≤ 2 * n ∧ steps n (Rc i j J) = some x := fun i' j' J' k' e hk hk' h' => by
      rw [e] at r
      obtain ⟨⟨n, hn, s⟩, v'⟩ := r
      obtain ⟨n', x, hn', s'⟩ := ih k' hk' v' h'
      exact ⟨n + n', x, by omega, steps_seq trans s s'⟩
    rw [halts_succ] at h
    split at h
    · cases h
    next h₁ =>
    split at h
    next h₂ =>
      by_cases e : i = j + 1
      · subst e
        cases J
        · rw [show j + 1 - j - 1 = 0 by omega, skip k _ _ (by simp; omega)] at h
          exact go (3 * (j + 1) - 3) 3 true k (by unfold next; nextcases) (by omega) (by omega)
            (by rw [show 3 * (j + 1) - 3 = 3 * j + 2 - 2 by omega]; exact h)
        · rw [show j + 1 - j - 1 = 0 by omega, same _ _ (by simp)] at h
          exact go (3 * (j + 1)) 1 false (k + 1) (by unfold next; nextcases) (by omega) (by omega) h
      · cases J
        · exact go _ (3 * j + 2) false (k + 1) (by unfold next; rw [ite_eq_right (by omega), ite_eq_left (by omega)]) (by omega) (by omega) h
        · exact go _ (3 * j + 3) true (k + 1) (by unfold next; rw [ite_eq_right (by omega), ite_eq_left (by omega)]) (by omega) (by omega) h
    next h₂ =>
      by_cases e : i + 2 = j
      · subst e
        cases J
        · rw [show i + 2 - i - 2 = 0 by omega] at h
          exact go (3 * i + 3) 1 false (k + 1) (by unfold next; nextcases) (by omega) (by omega) (by rw [← same _ _ (by omega)]; exact h)
        · rw [show i + 2 - i - 2 = 0 by omega, skip k _ _ (by simp)] at h
          exact go (3 * i + 3) 3 true k (by unfold next; nextcases) (by omega) (by omega) h
      · cases J
        · exact go _ (3 * i + 3) true (k + 1) (by
            unfold next; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)
            (by omega) (by omega) h
        · exact go _ (3 * i + 5) false (k + 1) (by
            unfold next; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl)
            (by omega) (by omega) h

#print axioms rare
#print axioms runs

end H159080.Rare
