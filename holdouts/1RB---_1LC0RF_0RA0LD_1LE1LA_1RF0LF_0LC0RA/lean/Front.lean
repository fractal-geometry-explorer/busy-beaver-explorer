import Push
import TM.Front

/-!
# 1RB---_1LC0RF_0RA0LD_1LE1LA_1RF0LF_0LC0RA: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H22247.Front

open TM TM.Push TM.Front H22247.Push

abbrev V : Tape → Tape → Prop := Visit (trans) .D .F .A

theorem t0 {u : Tape} : V (app [false, true, false] u) (app [true, true, false] u) := by
  exact ⟨.A, .inr rfl, fun R => ⟨3, rfl⟩⟩

theorem t1 {u : Tape} : V (app [true, true, false] u) (app [true, false, false] u) := by
  exact ⟨.F, .inl rfl, fun R => ⟨5, rfl⟩⟩

theorem t2 {u v : Tape}
    (hv : Visit (trans) .D .F .A ((u)) v) : V (app [true, false, false] u) (app [false, true, false] v) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  · exact ⟨.A, .inr rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, rfl⟩ <|
      Rch.trans (hv (app [false, true, true] R)) ⟨5, rfl⟩)⟩
  · exact ⟨.A, .inr rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, rfl⟩ <|
      Rch.trans (hv (app [false, true, true] R)) ⟨3, rfl⟩)⟩

theorem ts {u v w : Tape}
    (hv : Visit (trans) .D .F .A ((u)) v)
    (hw : Visit (trans) .D .F .A ((v)) w) : V (app [true, false, true, false] u) (app [true, false, true, false] w) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  all_goals obtain ⟨_, rfl | rfl, hw⟩ := hw
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨8, rfl⟩))⟩
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨6, rfl⟩))⟩
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨3, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨8, rfl⟩))⟩
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨3, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨6, rfl⟩))⟩

theorem zr {u : Tape} : V (app [false] u) (app [true] u) := by
  exact ⟨.A, .inr rfl, fun R => ⟨3, rfl⟩⟩

theorem o1 {u : Tape} : V (app [true, true, true, false] u) (app [true, false, true, false] u) := by
  exact ⟨.F, .inl rfl, fun R => ⟨5, rfl⟩⟩

theorem o2 {u : Tape} : V (app [true, true, false, false] u) (app [true, false, false, false] u) := by
  exact ⟨.F, .inl rfl, fun R => ⟨5, rfl⟩⟩

theorem os {u : Tape} : V (app [true, true, false, true, false] u) (app [true, false, false, true, false] u) := by
  exact ⟨.F, .inl rfl, fun R => ⟨5, rfl⟩⟩

theorem f1 {u v : Tape}
    (hv : Visit (trans) .D .F .A (app [true] (u)) v) : V (app [true, false, true, true, false] u) (app [true, false, true, false] v) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨app [true] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨12, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨8, rfl⟩)⟩
  · exact ⟨.F, .inl rfl, fun R => (Rch.trans (c' := ⟨app [true] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨12, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨6, rfl⟩)⟩

theorem base : Base V where
  t0 _ := t0
  t1 _ := t1
  t2 h := t2 h
  ts h h' := ts h h'
  z _ := zr
  o0 h h' := ts h h'
  o1 _ := o1
  o2 _ := o2
  os _ := os

abbrev B := base


theorem a1 : A1 V := by
  intro l g
  obtain ⟨v, hv, av⟩ := g.p.1.1.next
  exact (av.tk B .sep).step (f1 hv)

/-- **A round that starts from a clean word ends.** -/
theorem round_ends (l : List Tok) : ∃ y, V (a (word l)) y :=
  let ⟨y, h, _⟩ := (front B a1 l).next
  ⟨y, h⟩

theorem start : TM.steps (trans) 6 (blankCfg .A) = some (cfg .A (word [.d2])) := by
  have e : word [.d2] = y₀ := by simp [word, tk, Tok.cells, y₀, cons_false_blank]
  rw [e]; exact Push.start

/-- **If every round leaves a clean word, this machine never halts from blank tape**: a halt needs a round, starting from
a clean word, that leaves a word with cells out of step. -/
theorem not_halts_of_clean_rounds (H : ∀ k y, Rounds V (word [.d2]) k y → ∃ l, y = word l) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_clean (trans) rows (.inl rfl) base a1 start H h

end H22247.Front
