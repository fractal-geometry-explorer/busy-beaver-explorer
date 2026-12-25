import Push
import TM.Front

/-!
# 1RB---_1RC0LE_0LD0RF_1LB0RE_0RC0LE_1RD1RA: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  (Read in a mirror.)  Kernel only.
-/

namespace H139516.Front

open TM TM.Push TM.Front H139516.Push

abbrev V : Tape → Tape → Prop := Visit (mir trans) .F .E .E

theorem t0 {u : Tape} : V (app [false, true, false] u) (app [true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, rfl⟩⟩

theorem t1 {u : Tape} : V (app [true, true, false] u) (app [true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, rfl⟩⟩

theorem t2 {u v : Tape}
    (hv : Visit (mir trans) .F .E .E ((u)) v) : V (app [true, false, false] u) (app [false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true] R), .F⟩) ⟨7, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true] R)) ⟨5, rfl⟩)⟩

theorem ts {u v w : Tape}
    (hv : Visit (mir trans) .F .E .E ((u)) v)
    (hw : Visit (mir trans) .F .E .E ((v)) w) : V (app [true, false, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, true] R), .F⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, true] R), .F⟩) ⟨5, rfl⟩ <|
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
theorem fb : V (app [true, false, true, true, false] blank) (word [.sep, .sep, .d2]) := by
  have r : V (app [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, true, false, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    ⟨.E, .inl rfl, fun R => ⟨39, rfl⟩⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

theorem fd0 {u v : Tape}
    (hv : Visit (mir trans) .F .E .E ((u)) v) : V (app [true, false, true, true, false, false, true, false] u) (app [true, false, true, false, true, false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, true, true, false, false, false, true] R), .F⟩) ⟨8, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true, true, false, false, false, true] R)) ⟨22, rfl⟩)⟩

theorem fd1 {u : Tape} : V (app [true, false, true, true, false, true, true, false] u) (app [true, false, true, false, true, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨25, rfl⟩⟩

theorem fd2 {u : Tape} : V (app [true, false, true, true, false, true, false, false] u) (app [true, false, true, false, true, false, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨25, rfl⟩⟩

theorem fsep {u : Tape} : V (app [true, false, true, true, false, true, false, true, false] u) (app [true, false, true, false, true, false, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨25, rfl⟩⟩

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
  | nil => exact (all_word B [.sep, .sep, .d2]).step fb
  | cons t u =>
    have p := g.2.1.p.1
    obtain ⟨v, hv, av⟩ := (all_word B u).next
    obtain ⟨w, hw, aw⟩ := av.next
    obtain ⟨x, hx, ax⟩ := aw.next
    obtain ⟨y, hy, ay⟩ := ax.next
    cases t with
    | d0 => exact ((av.tk B .sep).tk B .sep).step (fd0 hv)
    | d1 => exact (((all_word B u).tk B .sep).tk B .sep).step (fd1)
    | d2 => exact (((p.z B).tk B .d2).tk B .sep).step (fd2)
    | sep => exact ((p.2.tk B .d2).tk B .sep).step (fsep)

/-- **A round that starts from a clean word ends.** -/
theorem round_ends (l : List Tok) : ∃ y, V (a (word l)) y :=
  let ⟨y, h, _⟩ := (front B a1 l).next
  ⟨y, h⟩

theorem start : TM.steps (mir trans) 27 (blankCfg .A) = some (cfg .D (word [.d1, .d2])) := by
  have e : word [.d1, .d2] = y₀ := by simp [word, tk, Tok.cells, y₀, cons_false_blank]
  rw [e]; exact Push.start

/-- **If every round leaves a clean word, this machine never halts from blank tape**: a halt needs a round, starting from
a clean word, that leaves a word with cells out of step. -/
theorem not_halts_of_clean_rounds (H : ∀ k y, Rounds V (word [.d1, .d2]) k y → ∃ l, y = word l) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_clean (mir trans) rows (.inr rfl) base a1 start H (mir_of_halts h)

end H139516.Front
