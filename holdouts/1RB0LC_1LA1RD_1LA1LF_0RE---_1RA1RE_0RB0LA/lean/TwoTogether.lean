import CleanEnd

/-!
# When several walls together pass

A group of `j` walls that leave together runs over the same pairs of tokens `j` times (`passes`).

* `passes_first`, `passes_second`: what it leaves.  In each pair up to `j` go over from the first token to the second.
* `clears_iff`: **when it passes.**  Exactly when each pair `0 0` is followed by a token `j` or more.
* `next_group`: **the next group.**  Sent an odd number of tokens later, it passes the same places if it has no more walls.
* `group_step`: one step of the left end with this condition.
* `mark_stops`: `0 0 0 1` lets no two walls pass, whichever way the pairs lie.
* `wall_leaves_mark`, `no_two_after_wall`: every wall that goes over a clean right end leaves `0 0 0 1` there.  So after it no two walls
  together pass.
-/

namespace H124153

open TM Piece

theorem pass_first (S : Seen) (i : Nat) : pass S (2 * i) = S (2 * i) - 1 := ite_eq_left (by omega)

theorem pass_second (S : Seen) (i : Nat) : pass S (2 * i + 1) = if S (2 * i) = 0 then S (2 * i + 1) else S (2 * i + 1) + 1 :=
  ite_eq_right (by omega)

theorem passes_first (i : Nat) : ∀ (j : Nat) (S : Seen), passes j S (2 * i) = S (2 * i) - j
  | 0, _ => rfl
  | j + 1, S => by
    show passes j (pass S) (2 * i) = _
    rw [passes_first i j, pass_first]; omega

theorem passes_second (i : Nat) : ∀ (j : Nat) (S : Seen), passes j S (2 * i + 1) = S (2 * i + 1) + min (S (2 * i)) j
  | 0, S => by show S (2 * i + 1) = _; omega
  | j + 1, S => by
    show passes j (pass S) (2 * i + 1) = _
    rw [passes_second i j, pass_first, pass_second]
    split <;> omega

/-- **When `j` walls together pass**: each pair `0 0` is followed by a token `j` or more. -/
theorem clears_iff : ∀ (j : Nat) (S : Seen), Clears j S ↔ ∀ i, S (2 * i) = 0 → S (2 * i + 1) = 0 → j ≤ S (2 * i + 2)
  | 0, _ => ⟨fun _ _ _ _ => Nat.zero_le _, fun _ => trivial⟩
  | j + 1, S => by
    have next (i : Nat) : pass S (2 * i + 2) = S (2 * i + 2) - 1 := pass_first S (i + 1)
    constructor
    · intro ⟨c, h⟩ i h0 h1
      have := (clears_iff j (pass S)).1 h i (by rw [pass_first]; omega) (by rw [pass_second]; simp [h0, h1])
      have := next i
      have : S (2 * i + 2) ≠ 0 := fun h2 => c i ⟨h0, h1, h2⟩
      omega
    · intro h
      refine ⟨fun i ⟨h0, h1, h2⟩ => by have := h i h0 h1; omega, (clears_iff j (pass S)).2 fun i h0 h1 => ?_⟩
      rw [pass_second] at h1
      split at h1
      · rename_i e
        have := h i e h1
        have := next i
        omega
      · omega

/-- **The next group**, an odd number of tokens later, passes the same places if it has no more walls. -/
theorem next_group {j k : Nat} {S : Seen} (h : Clears j S) (hk : k ≤ j) : Clears k ((passes j S).drop 1) := by
  refine (clears_iff _ _).2 fun i h0 h1 => ?_
  have h0 : passes j S (2 * i + 1) = 0 := h0
  have h1 : passes j S (2 * (i + 1)) = 0 := h1
  show k ≤ passes j S (2 * (i + 1) + 1)
  rw [passes_second] at h0 ⊢
  rw [passes_first] at h1
  by_cases hj : j = 0
  · omega
  · have := (clears_iff j S).1 h i (by omega) (by omega)
    have : S (2 * (i + 1)) = S (2 * i + 2) := rfl
    omega

/-- One step of the left end: `j` walls leave together and all of them pass. -/
theorem group_step {n j x : Nat} {S : Seen} {R : Tape} (h : Shows (n + 2 + j + 1) S R) (e : S 0 + j = x + 1)
    (c : ∀ i, S (2 * i + 1) = 0 → S (2 * i + 2) = 0 → j ≤ S (2 * i + 3)) :
    ∃ k Z, steps (k + 1) (conf (some j) R) = some (conf (some x) Z) ∧ Shows n (passes j (S.drop 1)) Z :=
  left_step h ((clears_iff j _).2 c) e

/-! ## The mark at the right end -/

/-- `0 0 0 1` lets no two walls pass, whichever way the pairs lie. -/
theorem mark_stops {S : Seen} {p j : Nat} (h0 : S p = 0) (h1 : S (p + 1) = 0) (h2 : S (p + 2) = 0) (h3 : S (p + 3) = 1) (hj : 2 ≤ j) :
    ¬ Clears j S := by
  intro h
  have h := (clears_iff j S).1 h
  rcases Nat.mod_two_eq_zero_or_one p with e | e
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i := ⟨p / 2, by omega⟩
    have := h i h0 h1
    omega
  · obtain ⟨i, rfl⟩ : ∃ i, p = 2 * i + 1 := ⟨p / 2, by omega⟩
    have : j ≤ S (2 * i + 1 + 3) := h (i + 1) h1 h2
    omega

/-- **Every wall that goes over a clean right end leaves `0 0 0 1`.** -/
theorem wall_leaves_mark {l l' : List Nat} {c c' : Nat} (s : Sends l c l' c') : ∃ m, full l' c' = m ++ [0, 0, 0, 1] := by
  have c2 : 2 ≤ c' := by have := s.length; omega
  have ⟨m, e⟩ : ∃ m, l' = m ++ [0, 0] := by
    clear c2
    induction s with
    | done => exact ⟨[], rfl⟩
    | pair _ _ _ ih => obtain ⟨m, rfl⟩ := ih; exact ⟨_ :: _ :: m, rfl⟩
  exact ⟨m, by simp [full, c2, e]⟩

/-- The tokens of a list, and tokens 1 after it. -/
def thenOnes (l : List Nat) : Seen := fun i => l.getD i 1

/-- **After it no two walls together pass**, however many tokens `d` in front of the mark are gone. -/
theorem no_two_after_wall {l l' : List Nat} {c c' d j : Nat} (s : Sends l c l' c') (hd : d + 2 ≤ l'.length) (hj : 2 ≤ j) :
    ¬ Clears j ((thenOnes (full l' c')).drop d) := by
  obtain ⟨m, e⟩ := wall_leaves_mark s
  have c2 : 2 ≤ c' := by have := s.length; omega
  have hm : l'.length = m.length + 2 := by
    have := congrArg List.length e
    simp [full, c2] at this
    omega
  have at_ (i : Nat) : ((thenOnes (full l' c')).drop d) (m.length - d + i) = [0, 0, 0, 1].getD i 1 := by
    show (full l' c').getD (m.length - d + i + d) 1 = _
    rw [e, show m.length - d + i + d = m.length + i by omega]
    simp [List.getD, List.getElem?_append_right]
  exact mark_stops (at_ 0) (at_ 1) (at_ 2) (at_ 3) hj

#print axioms clears_iff
#print axioms next_group
#print axioms group_step
#print axioms no_two_after_wall

end H124153
