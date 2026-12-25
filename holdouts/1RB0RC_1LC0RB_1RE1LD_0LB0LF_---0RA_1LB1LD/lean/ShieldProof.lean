import Shield

/-! The machine can halt only after the regular blocks at the right end of its tape have run out: a closed set given by two automata, with
exits, computed and checked by compiled evaluation (`native_decide`). Written by `tools/py/shield_exit.py`. -/

namespace H120990.Shield

open TM TM.DfaPair

/-- Once the automaton of the right half tape has left the short states, it does not come back to them. -/
theorem not_short {q : Nat} (hA : nearAuto.ok = true) (hq : q < nearAuto.n) (h : 38 ≤ rank q)
    (H : allBelow (fun q => decide (rank q < 38) || [false, true].all fun b => decide (38 ≤ rank (nearAuto.next q b)))
      nearAuto.n = true) : ∀ w : List Bool, 38 ≤ rank (nearAuto.go q w) ∧ nearAuto.go q w < nearAuto.n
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

/-- The head is at most 37 cells away from the blank tape on the right, none of the regular `blocks` of 24 cells lies between, and the
situation is none of the 194 turns. At each turn
19 cells of period 3 lie on the left of the head, at most 18 cells away. -/
def ShortEnd (c : Config) : Prop :=
  (∃ w, tail c.r = app w blank ∧ w.length ≤ 37) ∧
    (¬ ∃ w v t, v ∈ blocks ∧ tail c.r = app w (app v t)) ∧
    ¬ ∃ i, i < turnCount ∧ c.st = (turn i).st ∧ c.r 0 = (turn i).h ∧ tail c.r = app (turn i).near blank ∧
      ∃ t, c.l = app (turn i).far t

/-- `w` ends in 19 cells of period 3 that are not all 0, after at most `n` other cells. -/
def shielded (n : Nat) (w : List Bool) : Bool :=
  let v := w.drop (w.length - 19)
  decide (19 ≤ w.length) && decide (w.length ≤ n + 19) && v.any id && v.drop 3 == v.take 16

/-- Every turn has a regular stretch behind a filler of at most 18 cells. -/
theorem turns_shielded : allBelow (fun i => shielded 18 (turn i).far) turnCount = true := by native_decide

theorem cert_checked : cert = true := by native_decide

/-- If the machine halts from blank tape, its regular blocks on the right run out before: at some time after step 300000 the head is near the
right end, and the situation is not one of the turns. -/
theorem halts_needs_short_end (h : HaltsFromBlank) : ∃ n c, 300000 ≤ n ∧ steps n init = some c ∧ ShortEnd c := by
  have H := cert_checked
  obtain ⟨n, c, hn, hc, ql, qr, hl, hr, hm, he⟩ := runX_exit (by intro s; cases s <;> simp) H h
  have ⟨hL, hR⟩ := runX_ok H
  have hA := runX_also H
  simp only [also, Bool.and_eq_true] at hA
  obtain ⟨⟨⟨⟨hA1, hA2⟩, hA3⟩, hA4⟩, hA5⟩ := hA
  have hq : rank qr < 38 := by
    simp only [exit, Bool.and_eq_true, decide_eq_true_eq] at he
    exact he.1
  refine ⟨n, c, hn, hc, ?_, ?_, ?_⟩
  · obtain ⟨w, h1, h2⟩ := length_le hR hA1 hr hq
    exact ⟨w, h1, by omega⟩
  · rintro ⟨w, v, t, hv, e⟩
    rw [e] at hr
    obtain ⟨p1, hp1⟩ := hr.drop hR
    obtain ⟨p, hp⟩ := hp1.drop hR
    have h1 := allBelow_spec (List.all_eq_true.1 hA4 v hv) p (hp.lt hR)
    simp only [decide_eq_true_eq] at h1
    have h2 := (not_short hR ((hp.go v).lt hR) h1 hA5 w).1
    rw [← hr.unique hR ((hp.go v).go w)] at h2
    omega
  · rintro ⟨i, hi, h1, h2, h3, ⟨t, h4⟩⟩
    have h5 := allBelow_spec hA3 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h5
    rw [h4] at hl
    obtain ⟨p, hp⟩ := hl.drop hL
    have h6 := allBelow_spec (allBelow_spec hA2 _ h5.1) p (hp.lt hL)
    have h7 : ql = farAuto.go p (turn i).far := hl.unique hL (hp.go (turn i).far)
    have h8 : qr = nearAuto.cls (turn i).near := hr.unique hR ⟨(turn i).near, h3, rfl⟩
    have h9 := List.all_eq_true.1 h5.2 _ (List.contains_iff_mem.1 h6)
    rw [← go_append] at h9
    change (!(memT table farAuto nearAuto num (turn i).st (turn i).h (farAuto.go p (turn i).far) (nearAuto.cls (turn i).near) && exit (turn i).st (turn i).h (farAuto.go p (turn i).far) (nearAuto.cls (turn i).near))) = true at h9
    rw [← h7, ← h8, ← h1, ← h2, hm, he] at h9
    cases h9

#print axioms halts_needs_short_end

end H120990.Shield
