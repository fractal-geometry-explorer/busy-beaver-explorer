import Push
import TM.Front

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H60779.Front

open TM TM.Push TM.Front H60779.Push

abbrev V : Tape → Tape → Prop := Visit (trans) .D .E .E

theorem t0 {u : Tape} : V (app [false, true, false] u) (app [true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, rfl⟩⟩

theorem t1 {u : Tape} : V (app [true, true, false] u) (app [true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, rfl⟩⟩

theorem t2 {u v : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v) : V (app [true, false, false] u) (app [false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true] R)) ⟨5, rfl⟩)⟩

theorem ts {u v w : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v)
    (hw : Visit (trans) .D .E .E ((v)) w) : V (app [true, false, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, rfl⟩))⟩

theorem zr {u : Tape} : V (app [false] u) (app [true] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, rfl⟩⟩

theorem o1 {u : Tape} : V (app [true, true, true, false] u) (app [true, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, rfl⟩⟩

theorem o2 {u : Tape} : V (app [true, true, false, false] u) (app [true, false, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, rfl⟩⟩

theorem os {u : Tape} : V (app [true, true, false, true, false] u) (app [true, false, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, rfl⟩⟩

set_option maxRecDepth 4000 in
theorem fb : V (app [true, false, true, true, false] blank) (word [.sep, .d1]) := by
  have r : V (app [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    ⟨.E, .inl rfl, fun R => ⟨25, rfl⟩⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

theorem fd0 {u : Tape} : V (app [true, false, true, true, false, false, true, false] u) (app [true, false, true, false, true, true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨25, rfl⟩⟩

theorem fd1 {u : Tape} : V (app [true, false, true, true, false, true, true, false] u) (app [true, false, true, false, true, true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨29, rfl⟩⟩

theorem fd2 {u v : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v) : V (app [true, false, true, true, false, true, false, false] u) (app [true, false, true, false, true, false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true, true, false, false, false, true] R), .D⟩) ⟨12, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true, true, false, false, false, true] R)) ⟨22, rfl⟩)⟩

theorem fsep {u v w : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v)
    (hw : Visit (trans) .D .E .E ((v)) w) : V (app [true, false, true, true, false, true, false, true, false] u) (app [true, false, true, false, true, true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true, true, false, false, false, true] R), .D⟩) ⟨9, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, true, true, false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true, true, false, false, false, true] R), .D⟩) ⟨5, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true, true, false, false, false, true] R)) ⟨25, rfl⟩))⟩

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
  cases l with
  | nil => exact (all_word B [.sep, .d1]).step fb
  | cons t u =>
    have p := g.2.1.p.1
    obtain ⟨v, hv, av⟩ := (all_word B u).next
    obtain ⟨w, hw, aw⟩ := av.next
    obtain ⟨x, hx, ax⟩ := aw.next
    obtain ⟨y, hy, ay⟩ := ax.next
    cases t with
    | d0 => exact ((((all_word B u).tk B .sep).step (B.o1 _)).tk B .sep).step (fd0)
    | d1 => exact (((p.z B).tk B .d1).tk B .sep).step (fd1)
    | d2 => exact ((av.tk B .sep).tk B .sep).step (fd2 hv)
    | sep =>
      have q := (g.2.2 rfl 2).2
      exact ((q.tk B .d1).tk B .sep).step (fsep (visit₁ B u) (visit B u 1))

/-- **A round that starts from a clean word ends.** -/
theorem round_ends (l : List Tok) : ∃ y, V (a (word l)) y :=
  let ⟨y, h, _⟩ := (front B a1 l).next
  ⟨y, h⟩

theorem start : TM.steps (trans) 8 (blankCfg .A) = some (cfg .A (word [.d2])) := by
  have e : word [.d2] = y₀ := by simp [word, tk, Tok.cells, y₀, cons_false_blank]
  rw [e]; exact Push.start

/-- **If every round leaves a clean word, this machine never halts from blank tape**: a halt needs a round, starting from
a clean word, that leaves a word with cells out of step. -/
theorem not_halts_of_clean_rounds (H : ∀ k y, Rounds V (word [.d2]) k y → ∃ l, y = word l) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_clean (trans) rows (.inr rfl) base a1 start H h

end H60779.Front
