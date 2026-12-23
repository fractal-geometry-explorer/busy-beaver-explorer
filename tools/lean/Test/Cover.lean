import TM.Cover

/-!
# Examples for the coverage checker (`TM/Cover.lean`)

Small coverage statements proved by `decide +kernel`, one that fails with the word that shows why, and an
automaton as the set.
-/

namespace Test.Cover

open TM.Cover

/-- Every binary word is empty, starts with 0, or starts with 1. -/
theorem all_words {w : List Bool} (hw : ∀ c, c ∈ w → c ∈ [false, true]) :
    w = [] ∨ (∃ v, w = false :: v) ∨ ∃ v, w = true :: v := by
  have hc : coversPat [[Item.gap [false, true]]]
      [[], [.lit [false], .gap [false, true]], [.lit [true], .gap [false, true]]] 10 = true := by decide +kernel
  obtain ⟨p, hp, hm⟩ := pat_cover hc ⟨[.gap [false, true]], List.mem_cons_self, w, [], (List.append_nil w).symm, hw, rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact Or.inl hm
  · obtain ⟨v, rfl, _⟩ := hm; exact Or.inr (Or.inl ⟨v, rfl⟩)
  · obtain ⟨v, rfl, _⟩ := hm; exact Or.inr (Or.inr ⟨v, rfl⟩)

/-- Blocks: a word `(10)^a 11 (01)^b` is covered by three rule shapes (a = 0; a > 0 and b = 0; both > 0). -/
theorem blocks_cover : coversPat (α := Nat) [[.rep [1, 0], .lit [1, 1], .rep [0, 1]]]
    [[.lit [1, 1], .rep [0, 1]],
     [.lit [1, 0], .rep [1, 0], .lit [1, 1]],
     [.rep [1, 0], .lit [1, 0, 1, 1, 0, 1], .rep [0, 1]]] 100 = true := by decide +kernel

/-- Without the second rule the check fails ... -/
theorem blocks_gap : coversPat (α := Nat) [[.rep [1, 0], .lit [1, 1], .rep [0, 1]]]
    [[.lit [1, 1], .rep [0, 1]],
     [.rep [1, 0], .lit [1, 0, 1, 1, 0, 1], .rep [0, 1]]] 100 = false := by decide +kernel

/-- ... and `uncoveredPat` names the shortest word no rule matches: `10 11`. -/
theorem blocks_gap_word : uncoveredPat (α := Nat) [[.rep [1, 0], .lit [1, 1], .rep [0, 1]]]
    [[.lit [1, 1], .rep [0, 1]],
     [.rep [1, 0], .lit [1, 0, 1, 1, 0, 1], .rep [0, 1]]] 100 = some [1, 0, 1, 1] := by decide +kernel

/-- Exponents with a condition: even and odd runs together are all runs. -/
theorem parity : coversPat (α := Nat) [[.rep [7]]] [[.rep [7, 7]], [.lit [7], .rep [7, 7]]] 100 = true := by
  decide +kernel

/-- An automaton as the set: words over {0, 1} with no two 1s in a row (state 1 = just read a 1). -/
def noTwoOnes : NFA Nat := ⟨[(0, 0, 0), (0, 1, 1), (1, 0, 0)], [0, 1]⟩

/-- Five shapes that together catch every such word (0s around a run of `1 0`; ending `0 1`; the word `1`; `0 1 0`
inside; starting `1 0`). -/
theorem noTwoOnes_shape {w : List Nat} (hw : noTwoOnes.Acc 0 w) :
    ∃ p, p ∈ [[Item.gap [0], .rep [1, 0], .gap [0]], [.gap [0, 1], .lit [0, 1]], [.lit [1]],
              [.gap [0, 1], .lit [0, 1, 0], .gap [0, 1]], [.lit [1, 0], .gap [0, 1]]] ∧ PMatch p w :=
  nfa_pat_cover (fuel := 100) (by decide +kernel) hw

/-- The converse direction is a different question: not every word is in the first shape alone. -/
theorem noTwoOnes_not_first : coversNFA noTwoOnes 0 [toRx [Item.gap [0], .rep [1, 0], .gap [0]]] 100 = false := by
  decide +kernel

/-! Closure: two-sided rules. -/

/-- The set `(10)^a 11 (01)^b`. -/
def blocks : Rx Nat := toRx [.rep [1, 0], .lit [1, 1], .rep [0, 1]]

/-- A rule that moves one block across the middle keeps the word in the set, whatever stands around it. -/
theorem move_closed : closes blocks blocks
    [.gap [0, 1], .lit [1, 0, 1, 1] [1, 1, 0, 1], .gap [0, 1]] 100 = true := by decide +kernel

/-- Repeated words with the same exponent on both sides: all left blocks become right blocks. -/
theorem flip_closed : closes blocks blocks
    [.rep [1, 0] [], .lit [1, 1] [1, 1], .rep [] [0, 1], .gap [0, 1]] 100 = true := by decide +kernel

/-- A rule that breaks the shape is refused. -/
theorem bad_not_closed : closes blocks blocks
    [.gap [0, 1], .lit [1, 0, 1, 1] [1, 1, 1, 0], .gap [0, 1]] 100 = false := by decide +kernel

/-- Coverage and closure together: every word with a left block is a left instance of the move rule, and its
right instance is in the set again. -/
theorem move_step {w : List Nat} (hw : Matches (toRx [.lit [1, 0], .rep [1, 0], .lit [1, 1], .rep [0, 1]]) w) :
    ∃ w', RMatch [.gap [0, 1], .lit [1, 0, 1, 1] [1, 1, 0, 1], .gap [0, 1]] w w' ∧ Matches blocks w' := by
  obtain ⟨p, w', hp, hm, hw'⟩ := cover_closes (l' := blocks) (fuel := 100) (fuel' := 100)
    (rules := [[.gap [0, 1], .lit [1, 0, 1, 1] [1, 1, 0, 1], .gap [0, 1]]]) (by decide +kernel) (by decide +kernel) hw
  cases List.mem_singleton.mp hp
  exact ⟨w', hm, hw'⟩

end Test.Cover
