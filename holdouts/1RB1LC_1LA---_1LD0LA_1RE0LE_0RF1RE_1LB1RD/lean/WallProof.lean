import Wall

/-! The machine can halt only after the regular stretch at the left end of its tape has run out: a closed set given by two automata,
with exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/dfapair_exit.py`. -/

namespace H147121

open TM TM.DfaPair

/-- A word of period 6 with a 1 in it. -/
def regular (w : List Bool) : Bool := w.any id && w.drop 6 == w.take (w.length - 6)

/-- Every turn has 12 regular cells on the right side of the head, at most 4 cells away from it. -/
theorem turns_regular : ∀ e ∈ turns, ((List.range 5).any fun j =>
    decide (j + 12 ≤ e.far.length) && regular ((e.far.drop j).take 12)) = true := by
  decide

/-- The head is at most 16 cells away from the blank tape on the left, and it does not turn at the end of a long regular
stretch: the situation is none of the 42 `turns`. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, c.l = app w blank ∧ w.length ≤ 16) ∧
    ¬ ∃ e ∈ turns, c.st = e.st ∧ c.r 0 = e.h ∧ (∃ t, tail c.r = app e.far t) ∧ c.l = app e.near blank

theorem wall_checked : wallCert = true := by native_decide

/-- If the machine halts from blank tape, its regular stretch on the left runs out before: at some time after step 300000 the head
is near the left end and does not turn at the end of a long regular stretch. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, 300000 ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := wall_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  refine ⟨n, c, hn, hc, ?_, ?_⟩
  · have hq : rank ql < 17 := by
      simp only [exit, exitAt, Bool.and_eq_true, decide_eq_true_eq] at he
      exact he.1
    obtain ⟨w, h1, h2⟩ := length_le hL hA.1 hl hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨e, hmem, h1, h2, ⟨t, h3⟩, h4⟩
    have h5 := List.all_eq_true.1 hA.2 e hmem
    rw [h3] at hr
    obtain ⟨p, hp⟩ := hr.drop hR
    have h6 := allBelow_spec h5 p (hp.lt hR)
    have h7 : qr = farAuto.go p e.far := hr.unique hR (hp.go e.far)
    have h8 : ql = nearAuto.cls e.near := hl.unique hL ⟨e.near, h4, rfl⟩
    simp only [exit] at he
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h6
    cases h6

#print axioms halts_needs_short_end

end H147121
