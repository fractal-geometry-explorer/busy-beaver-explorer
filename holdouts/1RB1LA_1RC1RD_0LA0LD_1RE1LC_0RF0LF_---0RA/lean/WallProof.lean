import Wall

/-! The machine can halt only after its regular right part has become short: a closed set given by two automata, with exits, computed
and checked by compiled evaluation (`native_decide`). Written by `py/exits.py`. -/

namespace H100124

open TM TM.DfaPair

/-- Cells of the tape that repeats `11100`, read leftward from some place. -/
def regular (w : List Bool) : Bool :=
  [[true, true, true, false, false], [true, true, false, false, true], [true, false, false, true, true],
    [false, false, true, true, true], [false, true, true, true, false]].any fun p => ((p ++ p).take w.length).reverse == w

/-- Every turn has 10 regular cells to the left of the head, at most 3 cells away from it. -/
theorem turns_regular : ∀ e ∈ turns, ((List.range 4).any fun j => e.l.length == j + 10 && regular (e.l.drop j)) = true := by
  decide

/-- The head is at most 9 cells away from the blank tape on the right, and it does not turn at the end of a long regular stretch:
the situation is none of the 46 `turns`. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, tail c.r = app w blank ∧ w.length ≤ 9) ∧
    ¬ ∃ e ∈ turns, c.st = e.st ∧ c.r 0 = e.h ∧ (∃ t, c.l = app e.l t) ∧ tail c.r = app e.r blank

theorem wall_checked : wallCert = true := by native_decide

/-- If the machine halts from blank tape, its regular right part becomes short before: at some time after step 18334 the head is near
the right end and does not turn at the end of a long regular stretch. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, 18334 ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := wall_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨n, c, hn, hc, ?_, ?_⟩
  · have hq : rank qr < 10 := by
      simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hR hA.1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.2 e hmem
    rw [h3] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec h5 p (hp.lt hL)
    have h7 : ql = leftAuto.go p e.l := hl.unique hL (hp.go e.l)
    have h8 : qr = rightAuto.cls e.r := hr.unique hR ⟨e.r, h4, rfl⟩
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

#print axioms halts_needs_short_end

end H100124
