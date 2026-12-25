import Shield

/-! The machine can halt only after the regular blocks at the left end of its tape have run out: a closed set given by two automata, with
exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/shield_exit.py`. -/

namespace H111009.Shield

open TM TM.DfaPair

/-- Once the automaton of the left half tape has left the short states, it does not come back to them. -/
theorem not_short {q : Nat} (hA : nearAuto.ok = true) (hq : q < nearAuto.n) (h : 89 ≤ rank q)
    (H : allBelow (fun q => decide (rank q < 89) || [false, true].all fun b => decide (89 ≤ rank (nearAuto.next q b)))
      nearAuto.n = true) : ∀ w : List Bool, 89 ≤ rank (nearAuto.go q w) ∧ nearAuto.go q w < nearAuto.n
  | [] => ⟨h, hq⟩
  | b :: w => by
    obtain ⟨h1, h2⟩ := not_short hA hq h H w
    have h3 := allBelow_spec H _ h2
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h3
    rcases h3 with h3 | h3
    · omega
    · have h4 := List.all_eq_true.1 h3 b (by cases b <;> simp)
      simp only [decide_eq_true_eq] at h4
      exact ⟨h4, next_lt hA h2 b⟩

theorem go_append (A : Dfa) (q : Nat) (v : List Bool) : ∀ u : List Bool, A.go q (u ++ v) = A.go (A.go q v) u
  | [] => rfl
  | b :: u => by
    show A.next (A.go q (u ++ v)) b = A.next (A.go (A.go q v) u) b
    rw [go_append A q v u]

/-- The head is at most 88 cells away from the blank tape on the left, none of the regular `blocks` of 24 cells lies between, and the
situation is none of the 4635 turns. At each turn
24 cells of period 8 lie on the right of the head, at most 87 cells away. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, c.l = app w blank ∧ w.length ≤ 88) ∧
    (¬ ∃ w v t, v ∈ blocks ∧ c.l = app w (app v t)) ∧
    ¬ ∃ i, i < turnCount ∧ c.st = (turn i).st ∧ c.r 0 = (turn i).h ∧ c.l = app (turn i).near blank ∧
      ∃ t, tail c.r = app (turn i).far t

/-- `w` ends in 24 cells of period 8 that are not all 0, after at most `n` other cells. -/
def shielded (n : Nat) (w : List Bool) : Bool :=
  let v := w.drop (w.length - 24)
  decide (24 ≤ w.length) && decide (w.length ≤ n + 24) && v.any id && v.drop 8 == v.take 16

/-- Every turn has a regular stretch behind a filler of at most 87 cells. -/
theorem turns_shielded : allBelow (fun i => shielded 87 (turn i).far) turnCount = true := by native_decide

theorem cert_checked : cert = true := by native_decide

/-- If the machine halts from blank tape, its regular blocks on the left run out before: at some time after step 1300000 the head is near the
left end, and the situation is not one of the turns. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, 1300000 ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := cert_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  obtain ⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩ := hA
  have hq : rank ql < 89 := by
    simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1
  refine ⟨n, c, hn, hc, ?_, ?_, ?_⟩
  · obtain ⟨w, h1, h2⟩ := length_le hL hA1 hl hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨w, v, t, hv, e⟩
    rw [e] at hl
    obtain ⟨p1, hp1⟩ := hl.drop hL
    obtain ⟨p, hp⟩ := hp1.drop hL
    have h1 := allBelow_spec (List.all_eq_true.1 hA4 v hv) p (hp.lt hL)
    simp only [decide_eq_true_eq] at h1
    have h2 := (not_short hL ((hp.go v).lt hL) h1 hA5 w).1
    rw [← hl.unique hL ((hp.go v).go w)] at h2
    omega
  · rintro ⟨i, hi, h1, h2, h3, ⟨t, h4⟩⟩
    have h5 := allBelow_spec hA3 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    rw [h4] at hr
    obtain ⟨p, hp⟩ := hr.drop hR
    have h6 := allBelow_spec (allBelow_spec hA2 _ h5.1) p (hp.lt hR)
    have h7 : qr = farAuto.go p (turn i).far := hr.unique hR (hp.go (turn i).far)
    have h8 : ql = nearAuto.cls (turn i).near := hl.unique hL ⟨(turn i).near, h3, rfl⟩
    have h9 := List.all_eq_true.1 h5.2 _ (List.contains_iff_mem.1 h6)
    rw [← go_append] at h9
    change (!(memT table nearAuto farAuto num (turn i).st (turn i).h (nearAuto.cls (turn i).near) (farAuto.go p (turn i).far) && exit (turn i).st (turn i).h (nearAuto.cls (turn i).near) (farAuto.go p (turn i).far))) = true at h9
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h9
    cases h9

#print axioms halts_needs_short_end

end H111009.Shield
