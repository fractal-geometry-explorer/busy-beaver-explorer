import Edge

/-!
# Every return to the blank right end is safe until the next visit to the left edge

Hand-written.  `safe_return`: in the run from blank tape, started in any state, take any step at which the tape from the head on to the
right is blank.  From there the machine does not halt before the head goes left of the leftmost cell visited so far.
So a halt can only come after a visit to the left edge and before the head next stands on a blank right side.
-/

namespace H60438

open TM

/-- Zeros at even heights only: the cells are a row of pairs. -/
theorem left_of_zeros : ∀ (m : Nat) (l : Tape), (∀ i, i < m → l i = false → (m - 1 - i) % 2 = 0) →
    ∃ i, Left m i l ∧ (m % 2 = 0 → i = 2 ∨ i = 3) ∧ (m % 2 = 1 → i = 0 ∨ i = 1)
  | 0, l, _ => ⟨2, .floor 2 l (by omega), fun _ => .inl rfl, fun h => absurd h (by omega)⟩
  | m + 1, l, h => by
    obtain ⟨i, hl, h0, h1⟩ := left_of_zeros m (tail l) (fun i hi hz => by have := h (i + 1) (by omega) hz; omega)
    have e : cons (l 0) (tail l) = l := cons_head_tail l
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · have hn : nextK i (l 0) = some (if l 0 then 1 else 0) := by rcases h0 hm with rfl | rfl <;> rfl
      refine ⟨if l 0 then 1 else 0, e ▸ .push (l 0) hl hn, fun h => absurd h (by omega), fun _ => ?_⟩
      cases l 0 <;> simp
    · have ht : l 0 = true := by
        cases hz : l 0 with
        | true => rfl
        | false => have := h 0 (by omega) hz; omega
      have hn : nextK i (l 0) = some (i + 2) := by rw [ht]; rcases h1 hm with rfl | rfl <;> rfl
      refine ⟨i + 2, e ▸ .push (l 0) hl hn, fun _ => ?_, fun h => absurd h (by omega)⟩
      rcases h1 hm with rfl | rfl <;> simp

theorem row_blank (q : St) : ∃ m, EdgeRow m (blankCfg q) := by
  cases h : even q
  · exact ⟨1, ⟨fun i _ _ => by omega, .inr (by simp [blankCfg, h])⟩, fun _ _ => rfl⟩
  · exact ⟨0, ⟨fun i hi => absurd hi (by omega), .inr (by simp [blankCfg, h])⟩, fun _ _ => rfl⟩

/-- **Every return to the blank right end is safe until the next visit to the left edge.**  m is the distance from the leftmost cell
visited so far (one more if the run starts in B, D or F and has not been left of its start): left of it the tape is blank. -/
theorem safe_return (q : St) (n : Nat) (c : Config) (h : steps n (blankCfg q) = some c) (hr : c.r = TM.blank) :
    ∃ m, (∀ i, m ≤ i → c.l i = false) ∧
      ∀ k d, steps k c = some d → step d = none → ∃ j, j < k ∧ Visit m c j := by
  obtain ⟨m0, h0⟩ := row_blank q
  obtain ⟨m, hm⟩ := height_steps n m0 _ c h0 h
  obtain ⟨i, hl, _, _⟩ := left_of_zeros m c.l hm.inv.zeros
  have hg : Good m c := by
    refine ⟨i, hl, ?_⟩
    rw [hr]
    exact blank_safe _ (by have := num_lt c.st; have := left_lt hl; omega)
  exact ⟨m, hm.blank, fun k d h1 h2 => halt_after_visit hg h1 h2⟩

end H60438

#print axioms H60438.safe_return
