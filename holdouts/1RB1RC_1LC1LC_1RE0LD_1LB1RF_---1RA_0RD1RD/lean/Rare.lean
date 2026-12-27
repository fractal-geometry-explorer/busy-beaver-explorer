import Macro
import TM.SubTripleCount

/-!
# Few pairs `(u, v)` halt

The rounds `next` of `Macro.lean` subtract the smaller number from the larger and triple the smaller.  `TM.SubTripleCount.twin_rare`
counts the halting pairs: of all pairs with `u + v` in `[N, N + 2^k)`, at most `8 · 2^k` halt within `k` rounds.  `runs`: from all
others with `u ≥ 3` the machine makes at least `k` steps.
-/

namespace H151747.Rare

open TM PairCount SubTripleCount

/-- The tag of a family. -/
def tag : K → Bool
  | .p => false
  | .q => true

/-- **Few pairs halt.** -/
theorem rare (f : K) (k N : Nat) : total (halts k (tag f)) N (2 ^ k) ≤ 8 * 2 ^ k := twin_rare _ k N

/-- **All other pairs run on.** -/
theorem runs : ∀ {k : Nat} {f : K} {u v : Nat}, 3 ≤ u → halts k (tag f) u v = 0 → ∃ n x, k ≤ n ∧ steps n (enc f u v) = some x
  | 0, _, _, _, _, _ => ⟨0, _, Nat.le_refl _, rfl⟩
  | k + 1, f, u, v, hu, h => by
    rw [halts_succ] at h
    split at h
    · cases h
    next h₁ =>
    have go : ∀ f' u' v', next (f, u, v) = some (f', u', v') → 3 ≤ u' → halts k (tag f') u' v' = 0 →
        ∃ n x, k + 1 ≤ n ∧ steps n (enc f u v) = some x := fun f' u' v' e hu' h' => by
      obtain ⟨n, s⟩ := round f u v hu e
      obtain ⟨n', x, hn, s'⟩ := runs hu' h'
      exact ⟨n + 1 + n', x, by omega, steps_seq trans s s'⟩
    split at h
    · next h₂ => cases f
                 · exact go .p (3 * u + 2) _ (by simp only [next]; rw [ite_eq_right h₁, ite_eq_left h₂]; rfl) (by omega) h
                 · exact go .q (3 * u + 3) _ (by simp only [next]; rw [ite_eq_right h₁, ite_eq_left h₂]; rfl) (by omega) h
    · next h₂ => cases f
                 · exact go .q (3 * v + 3) _ (by simp only [next]; rw [ite_eq_right h₁, ite_eq_right h₂]; rfl) (by omega) h
                 · exact go .p (3 * v + 5) _ (by simp only [next]; rw [ite_eq_right h₁, ite_eq_right h₂]; rfl) (by omega) h

#print axioms rare
#print axioms runs

end H151747.Rare
