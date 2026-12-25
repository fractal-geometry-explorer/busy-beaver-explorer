import Gate

/-!
# The gate does come from some ordinary positions

`Gate.lean` shows that a stop needs the gate.  Here is one tidy position from which the gate comes, after 6,020 trip rules, three
rules before two blocks 4 stand in a row.  So "tidy" alone, or any other property that this position has and every rule keeps,
cannot show that the gate never comes.  Nothing here says that a run from blank tape reaches this position.
-/

namespace H156554

/-- An ordinary position: state F, blocks 5 5 4 behind the head. -/
def spot : Trip := .F [5, 5, 4]
  [4, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 1, 2, 2, 4, 2, 2, 2, 2, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 4, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 1, 2, 1, 2, 2, 2, 2, 2, 2, 1, 2, 2, 1, 2, 2, 1, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 4, 2, 2, 2, 1, 2, 2, 2, 2, 1, 2, 2, 2, 2, 4, 2, 2, 2]

instance (G : List Nat) : Decidable (Twin G) := by unfold Twin; split <;> infer_instance

instance (G : List Nat) : Decidable (Soft G) := by unfold Soft; split <;> infer_instance

instance (G : List Nat) : Decidable (Calm G) := inferInstanceAs (Decidable (_ ∧ _))

instance (g : Nat) (G : List Nat) : Decidable (Then g G) := by unfold Then; split <;> infer_instance

instance decClean : (G : List Nat) → Decidable (Clean G)
  | [] => isTrue trivial
  | _ :: G => have := decClean G; inferInstanceAs (Decidable (_ ∧ _ ∧ _))

instance (t : Trip) : Decidable t.Gate := by unfold Trip.Gate; split <;> infer_instance

theorem spot_tidy : spot.Tidy :=
  .f (by simp) (by simp [Blocks]) (by decide +kernel) (by simp)

/-- **The gate comes from a tidy position.** -/
theorem gate_from_spot : ∃ t, nexts 6020 spot = some t ∧ t.Gate := by
  have h : ((nexts 6020 spot).any fun t => decide t.Gate) = true := by decide +kernel
  match e : nexts 6020 spot, h with
  | some t, h => exact ⟨t, rfl, by simpa [e] using h⟩

end H156554

#print axioms H156554.spot_tidy
#print axioms H156554.gate_from_spot
