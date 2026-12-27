import Steps

/-!
# 1RB---_1LC1RE_0LD0LC_1RD0RB_1RF0RB_0LF1RA: 10,000 overflows

The 10,000th configuration of the orbit has `M = 1,037,350`, evaluated with compiled code (`native_decide`, `check_long.sh`; the kernel runs out of stack this far).
So there is no halt in the first `2^1037000` steps, more than 10^312,170.
-/

namespace H132322

open TM

theorem orbit_10000 : (orbit 10000).map (fun p => decide (2 ^ 1037000 + 1 + p.2.1 / 2 ≤ 2 ^ (p.1 - 1))) = some true := by
  native_decide

/-- **No halt in the first `2^1037000` steps.** -/
theorem no_halt_long : ∀ s, s ≤ 2 ^ 1037000 → ∃ c, steps s init = some c := by
  have h := orbit_10000
  cases e : orbit 10000 with
  | none => rw [e] at h; cases h
  | some p =>
    obtain ⟨M, Y, C⟩ := p
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq, decide_eq_true_eq] at h
    intro s hs
    exact runs_of_orbit e s (by omega)

end H132322

#print axioms H132322.no_halt_long
