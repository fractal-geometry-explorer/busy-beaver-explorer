import Orbit

/-!
# The first 300 rebuilds of the map after s0, evaluated by the kernel

The orbit of `nextS` from s0 (m = 28) goes on for 300 rebuilds, every walk stopping with a pair to spare below the
top of the counter; the down-counter then has m = 2358 digits, and the run from blank tape reaches that V = 0 moment.
(`decide +kernel`, about two minutes.)
-/

namespace H163594
open TM

theorem orb_300 : (orb s0 300).map (fun s => s.2) = some 2358 := by decide +kernel

theorem blank_reaches_2358 : ∃ s : MState, s.2 = 2358 ∧ Reach init (mc s) := by
  have h := orb_300
  cases e : orb s0 300 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨-, t, -, ht⟩ := orb_reach s0 good_s0 300 s e
    exact ⟨s, h, blank_to_s0.trans ⟨t, ht⟩⟩

end H163594
