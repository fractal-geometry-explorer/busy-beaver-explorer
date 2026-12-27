import Wall

/-! The machine can halt only after the regular stretch at the right end of its tape has run out: a closed set given by two automata,
with exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/dfapair_exit.py`. -/

namespace H98995

open TM TM.DfaPair

/-- A word of period 8 with a 1 in it. -/
def regular (w : List Bool) : Bool := w.any id && w.drop 8 == w.take (w.length - 8)

/-- Every turn has 16 regular cells on the left side of the head, at most 4 cells away from it. -/
theorem turns_regular : ∀ e ∈ turns, ((List.range 5).any fun j =>
    decide (j + 16 ≤ e.far.length) && regular ((e.far.drop j).take 16)) = true := by
  decide

/-- The head is at most 20 cells away from the blank tape on the right, and it does not turn at the end of a long regular
stretch: the situation is none of the 44 `turns`. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, tail c.r = app w blank ∧ w.length ≤ 20) ∧
    ¬ ∃ e ∈ turns, c.st = e.st ∧ c.r 0 = e.h ∧ (∃ t, c.l = app e.far t) ∧ tail c.r = app e.near blank

theorem wall_checked : wallCert = true := by native_decide

/-- If the machine halts from blank tape, its regular stretch on the right runs out before: at some time after step 300000 the head
is near the right end and does not turn at the end of a long regular stretch. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, 300000 ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := wall_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨n, c, hn, hc, ?_, ?_⟩
  · have hq : rank qr < 21 := by
      simp only [exit, exitAt, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hR hA.1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.2 e hmem
    rw [h3] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec h5 p (hp.lt hL)
    have h7 : ql = farAuto.go p e.far := hl.unique hL (hp.go e.far)
    have h8 : qr = nearAuto.cls e.near := hr.unique hR ⟨e.near, h4, rfl⟩
    simp only [exit] at he
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

#print axioms halts_needs_short_end

end H98995
