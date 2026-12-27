import Map
import TM.PairBlocks

/-!
# Whole blocks of rounds

A round start of the machine is `K2 a c` with `a` even.  Write `a = 2v + 4` and `c = 2u + 14` (`c` even, family `false`)
or `c = 2u + 1` (`c` odd, family `true`).  In `u`, `v` the map `mapc` is the plain map of `TM.PairBlocks` (`par`,
`tie`), so a long run of the plain map by whole blocks (`far`) is a run of the machine (`far_steps`).
-/

namespace H35366

open TM

/-- The plain map: `u < v`: `(3u + 11 or 4, v - u - 1)`; `u ≥ v + 2`: `(3v + 19 or -1, u - v - 2)` and the family
changes; `u = v`, `u = v + 1`: halt. -/
def par : PairBlocks.Par where
  κ₀ := 11
  κ₁ := 4
  β₀ := 19
  β₁ := -1
  δ := 3
  hκ₀ := by omega
  hκ₁ := by omega
  hβ₀ := by omega
  hβ₁ := by omega
  hδ := by omega

/-- `K2 74 30` in the new counts. -/
def start0 : PairBlocks.St := (false, 8, 35)

theorem start_dom : PairBlocks.Dom start0 := by simp only [PairBlocks.Dom, start0]; omega

def aOf (s : PairBlocks.St) : Nat := (2 * s.2.2 + 4).toNat
def cOf (s : PairBlocks.St) : Nat := (if s.1 then 2 * s.2.1 + 1 else 2 * s.2.1 + 14).toNat

theorem mapc_next {s t : PairBlocks.St} (hd : PairBlocks.Dom s) (h6 : 6 ≤ cOf s)
    (hn : PairBlocks.next par s = some t) : mapc (aOf s) (cOf s) = .ok (aOf t) (cOf t) := by
  obtain ⟨J, u, v⟩ := s
  simp only [PairBlocks.Dom] at hd
  simp only [PairBlocks.next] at hn
  split at hn
  · cases hn
  · split at hn <;> cases hn <;> cases J <;>
      simp only [aOf, cOf, PairBlocks.Par.κ, PairBlocks.Par.β, par, Bool.false_eq_true, ite_true, ite_false,
        Bool.not_true, Bool.not_false] at h6 ⊢ <;>
      unfold mapc <;> repeat' split
    all_goals first | (exfalso; omega) | (congr 1 <;> omega)

/-- **The two orbits are the same.** -/
theorem tie : ∀ n s, PairBlocks.orbit par start0 n = some s → orbit n = .ok (aOf s) (cOf s) := by
  intro n
  induction n with
  | zero => intro s h; cases h; rfl
  | succ n ih =>
    intro s h
    simp only [PairBlocks.orbit] at h
    cases ho : PairBlocks.orbit par start0 n with
    | none => rw [ho] at h; cases h
    | some r =>
      rw [ho] at h
      have hr := ih r ho
      simp only [orbit, hr]
      exact mapc_next (PairBlocks.orbit_dom par start_dom n r ho) ((orbit_dom n).2 _ _ hr).2.2 h

/-- Reaching the round start `K2 a c` takes at least `a + c` steps. -/
theorem steps_big {m a c : Nat} (hc : 1 ≤ c) (h : steps m init = some (K2 a c)) : a + c ≤ m := by
  refine Classical.byContradiction fun hm => ?_
  have hz := (PairBlocks.support trans m 0 _ (fun i _ => ⟨rfl, rfl⟩) h (a + (c - 1 + 1)) (by omega)).2
  have hr : (rep a [true] (cons false (rep c [true] blank))) (a + (c - 1 + 1)) = true := by
    rw [PairBlocks.rep_one_after]
    exact PairBlocks.rep_one blank c (c - 1) (by omega)
  exact absurd (hr.symm.trans hz) (by decide)

/-- **What a successful run proves**: no halt in the first `R` rounds, nor in the first `2^(B+1)` steps. -/
theorem far_steps {R B : Nat} (h : PairBlocks.far par start0 R B = true) :
    (∀ i, i ≤ R → ∃ a c, orbit i = .ok a c) ∧ ∃ m c, 2 ^ (B + 1) ≤ m ∧ steps m init = some c := by
  obtain ⟨ha, n, J, u, v, ho, hB⟩ := PairBlocks.far_sound par start_dom h
  constructor
  · intro i hi
    cases hs : PairBlocks.orbit par start0 i with
    | none => exact absurd hs (ha i hi)
    | some s => exact ⟨_, _, tie i s hs⟩
  · obtain ⟨m, _, hr⟩ := orbit_reach n _ _ (tie n _ ho)
    have h6 := ((orbit_dom n).2 _ _ (tie n _ ho)).2.2
    have := steps_big (by omega) hr
    refine ⟨m, _, ?_, hr⟩
    rw [Nat.pow_succ]
    cases J <;> simp only [cOf, Bool.false_eq_true, ite_true, ite_false] at this <;> omega

end H35366
