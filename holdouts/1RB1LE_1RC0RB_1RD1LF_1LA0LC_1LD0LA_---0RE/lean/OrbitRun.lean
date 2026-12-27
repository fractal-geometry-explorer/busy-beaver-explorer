import Orbit

/-!
# The first 300 rebuilds of the map after s0, evaluated by the kernel

The orbit of `nextS` from s0 (n = 24) goes on for 300 rebuilds, every one covered by `mac`; V then has n = 1593
digits, and the run from blank tape reaches that V = 0 moment.  (`decide +kernel`, about one minute.)
-/

namespace H14216
open TM

theorem orb_300 : (orb s0 300).map (fun s => s.2.2.2) = some 1593 := by decide +kernel

theorem blank_reaches_1593 : ∃ s : MState, s.2.2.2 = 1593 ∧ Reach init (mc s) := by
  have h := orb_300
  cases e : orb s0 300 with
  | none => rw [e] at h; cases h
  | some s =>
    rw [e] at h
    simp only [Option.map_some, Option.some.injEq] at h
    obtain ⟨-, t, -, ht⟩ := orb_reach s0 good_s0 300 s e
    exact ⟨s, h, blank_to_s0.trans ⟨t, ht⟩⟩

end H14216
