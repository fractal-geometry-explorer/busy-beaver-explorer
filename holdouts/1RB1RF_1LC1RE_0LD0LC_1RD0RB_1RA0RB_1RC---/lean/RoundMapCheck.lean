import RoundMap

/-!
# The blank-tape run enters the round map

After 38 steps from blank tape the machine is at `Z 1 2`.
-/

namespace H152797

namespace RoundMap

open TM

theorem start : steps 38 init = some (Z 1 2) := by
  have h : TM.fsteps trans 38 (FCfg.blank .A)
      = some (⟨[false, true, true, true, true], [false, false, false, true], .B⟩ : FCfg St) := by
    decide +kernel
  show TM.steps trans 38 (FCfg.blank St.A).toCfg = _
  rw [FCfg.steps_eq, h]
  unfold Z BC
  rw [rc_eq 1 2 (by decide)]
  rfl

/-- **If the rounds from (1, 2) never stop, the machine never halts from blank tape.** -/
theorem not_halts_of_rounds (h : ∀ n, orbit 1 2 n ≠ none) : ¬ HaltsFromBlank :=
  not_halts_of_orbit ⟨38, by decide, start⟩ h

end RoundMap
end H152797
#print axioms H152797.RoundMap.not_halts_of_rounds
