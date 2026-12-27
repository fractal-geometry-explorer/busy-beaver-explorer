import Orbit

/-!
# The first 100 rebuilds of the map after `s4`, evaluated by the kernel

The orbit of `nextS` from `s4` (n = 287) goes on for 100 more rebuilds, every walk stopping with a pair to spare
below the top of the counter; at the end the down-counter has n = 5937 digits.  By `orb_reach` and `blank_to_s4`
the run from blank tape reaches that V = 0 moment.  (`decide +kernel`, about two minutes.)
-/

namespace H49767
open TM

theorem orb_100 : (orb s4 100).map (fun s => s.2.2) = some 5937 := by decide +kernel

/-- The run from blank tape reaches a V = 0 moment whose down-counter has 5937 digits. -/
theorem blank_reaches_5937 : ∃ s : MState, s.2.2 = 5937 ∧ Reach init (mc s) := by
  have h := orb_100
  cases e : orb s4 100 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨-, t, -, ht⟩ := orb_reach s4 good_s4 100 s e
    exact ⟨s, h, blank_to_s4.trans ⟨t, ht⟩⟩

end H49767
