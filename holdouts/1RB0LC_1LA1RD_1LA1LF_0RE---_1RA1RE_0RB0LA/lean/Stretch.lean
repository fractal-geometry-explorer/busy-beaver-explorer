import Groups

/-!
# Stretches of empty tokens

* `clean_short`, `clean_short_end`: a wall without a bad meeting leaves at most three empty tokens in a row, on the way and at the right end.
* `long_bad`: a wall that comes to four or more in a row has a bad meeting.  So longer stretches come only from bad meetings, and only bad meetings follow.
* `dissolves`: a wall can dissolve right in front of a stretch and make it four tokens longer, for every length of the stretch and every rest.
-/

namespace H124153

open TM Piece

/-- Four empty tokens in a row, from place `i` on. -/
def Four (S : Seen) (i : Nat) : Prop := S i = 0 ∧ S (i + 1) = 0 ∧ S (i + 2) = 0 ∧ S (i + 3) = 0

theorem pass_even {S : Seen} {k : Nat} : pass S (2 * k) = S (2 * k) - 1 := by
  unfold pass; rw [ite_eq_left (by omega)]

/-- An empty token on a second place was there before, with an empty one in front of it. -/
theorem pass_odd {S : Seen} {k : Nat} (h : pass S (2 * k + 1) = 0) : S (2 * k) = 0 ∧ S (2 * k + 1) = 0 := by
  unfold pass at h
  rw [ite_eq_right (by omega), show 2 * k + 1 - 1 = 2 * k from rfl] at h
  by_cases e : S (2 * k) = 0
  · rw [ite_eq_left e] at h; exact ⟨e, h⟩
  · rw [ite_eq_right e] at h; omega

/-- **A clean wall leaves no four empty tokens in a row.** -/
theorem clean_short {S : Seen} (h : Clear S) (i : Nat) : ¬Four (pass S) i := by
  intro ⟨h0, h1, h2, h3⟩
  obtain ⟨k, hk⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact h k ⟨(pass_odd h1).1, (pass_odd h1).2, (pass_odd (k := k + 1) h3).1⟩
  · exact h k ⟨(pass_odd h0).1, (pass_odd h0).2, (pass_odd (k := k + 1) h2).1⟩

/-- **Four empty tokens in a row always mean a bad meeting.** -/
theorem long_bad {S : Seen} {i : Nat} (h : Four S i) : ¬Clear S := by
  intro c
  obtain ⟨h0, h1, h2, h3⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, i = 2 * k ∨ i = 2 * k + 1 := ⟨i / 2, by omega⟩
  rcases hk with rfl | rfl
  · exact c k ⟨h0, h1, h2⟩
  · exact c (k + 1) ⟨h1, h2, h3⟩

/-- The same at the right end. -/
theorem clean_short_end : ∀ (L : Nat) (S : Seen), ClearEnd L S → ∀ i, ¬Four (passEnd L S) i
  | 0, _, h, _ => h.elim
  | L + 1, S, ⟨h, h'⟩, i => by
    intro ⟨h0, h1, h2, h3⟩
    have second : (if S 0 = 0 then S 1 else S 1 + 1) = 0 → S 0 = 0 ∧ S 1 = 0 := by
      intro e
      by_cases z : S 0 = 0
      · rw [ite_eq_left z] at e; exact ⟨z, e⟩
      · rw [ite_eq_right z] at e; omega
    match i with
    | i + 2 =>
      match L, h' with
      | 0, _ => match i with
        | 0 => exact absurd h3 (Nat.succ_ne_zero 0)
        | 1 => exact absurd h2 (Nat.succ_ne_zero 0)
        | 2 => exact absurd h1 (Nat.succ_ne_zero 0)
        | i + 3 => exact absurd h0 (Nat.succ_ne_zero 0)
      | L + 1, .inl e => exact absurd e.2 (Nat.succ_ne_zero L)
      | L + 1, .inr c => exact clean_short_end (L + 1) (S.drop 2) c i ⟨h0, h1, h2, h3⟩
    | 0 =>
      obtain ⟨a, b⟩ := second h1
      match L, h' with
      | 0, .inl e => exact e.1 b
      | 0, .inr c => exact c
      | L + 1, _ =>
        have z : S 2 = 0 := by
          by_cases z : S 2 = 0
          · exact z
          · have e : (if S 2 = 0 then S 3 else S 3 + 1) = 0 := h3
            rw [ite_eq_right z] at e; omega
        exact h ⟨a, b, z⟩
    | 1 =>
      obtain ⟨a, b⟩ := second h0
      match L, h' with
      | 0, .inl e => exact e.1 b
      | 0, .inr c => exact c
      | L + 1, _ =>
        have z : S 2 = 0 := by
          by_cases z : S 2 = 0
          · exact z
          · have e : (if S 2 = 0 then S 3 else S 3 + 1) = 0 := h2
            rw [ite_eq_right z] at e; omega
        exact h ⟨a, b, z⟩

theorem dissolves_word : alone 50 3 ([N 0, tok 0, tok 1, tok 0, tok 1], 0) = some ([tok 2, tok 1, tok 0, tok 0, tok 0, tok 0], 1) := by decide +kernel

/-- **A wall dissolves in front of a stretch**: three visits later there are `n + 4` empty tokens in a row where there were `n`. -/
theorem dissolves {X : Nat → Tape} (hX : ∀ i, Next (X i) (X (i + 1))) (n : Nat) :
    Nexts 3 (ahead 0 (app (tT [0, 1, 0, 1]) (app (tT (List.replicate n 0)) (X 0))))
      (app (tT [2, 1]) (app (tT (List.replicate (n + 4) 0)) (X 1))) := by
  have h := group_alone (Y := fun i => app (tT (List.replicate n 0)) (X i)) (fun i => next_tokens _ (hX i)) 50 3 dissolves_word
  exact h

#print axioms clean_short
#print axioms long_bad
#print axioms clean_short_end
#print axioms dissolves

end H124153
