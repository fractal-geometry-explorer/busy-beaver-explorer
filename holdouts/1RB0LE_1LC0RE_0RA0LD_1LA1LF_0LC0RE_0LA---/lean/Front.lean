import Push
import TM.Front

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H2327.Front

open TM TM.Push TM.Front H2327.Push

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

theorem fE {u v w : Tape}
    (hv : Pass (trans) .F .E false ((u)) v)
    (hw : Visit (trans) .D .E .E (app [false] (v)) w) : V (app [true, false, true, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [true, false, false, false, true] R), .F⟩) ⟨5, rfl⟩ <|
      Rch.trans (hv (app [true, false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨app [false] (v), cons false (app [false, true, false, true] R), .D⟩) ⟨6, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, rfl⟩))⟩

theorem fB {u v w : Tape}
    (hv : Pass (trans) .F .B true ((u)) v)
    (hw : Visit (trans) .D .E .E (app [true] (v)) w) : V (app [true, false, true, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => (Rch.trans (c' := ⟨(u), cons false (app [true, false, false, false, true] R), .F⟩) ⟨5, rfl⟩ <|
      Rch.trans (hv (app [true, false, false, false, true] R)) <|
      (Rch.trans (c' := ⟨app [true] (v), cons false (app [false, true, false, true] R), .D⟩) ⟨6, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, rfl⟩))⟩

theorem p0E {u v : Tape}
    (hv : Pass (trans) .F .E false ((u)) v) : Pass (trans) .F .E false (app [false, true, false] u) (app [true, false, false] v) := by
  exact fun R => (Rch.trans (c' := ⟨(u), cons false (app [true, false, true] R), .F⟩) ⟨5, rfl⟩ <|
      Rch.trans (hv (app [true, false, true] R)) ⟨5, rfl⟩)

theorem p0B {u v : Tape}
    (hv : Pass (trans) .F .B true ((u)) v) : Pass (trans) .F .E false (app [false, true, false] u) (app [true, false, true] v) := by
  exact fun R => (Rch.trans (c' := ⟨(u), cons false (app [true, false, true] R), .F⟩) ⟨5, rfl⟩ <|
      Rch.trans (hv (app [true, false, true] R)) ⟨5, rfl⟩)

theorem p1 {u v : Tape}
    (hv : Visit (trans) .D .E .E (app [false] (u)) v) : Pass (trans) .F .E false (app [true, true, false] u) (app [true, false] v) := by
  exact fun R => (Rch.trans (c' := ⟨app [false] (u), cons false (app [false, true] R), .D⟩) ⟨8, rfl⟩ <|
      Rch.trans (hv.e (app [false, true] R)) ⟨4, rfl⟩)

theorem p2 {u v : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v) : Pass (trans) .F .B true (app [true, false, false] u) (app [false, true, false] v) := by
  exact fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, true, false] R), .D⟩) ⟨7, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, false] R)) ⟨7, rfl⟩)

theorem ps {u v w x : Tape}
    (hv : Visit (trans) .D .E .E ((u)) v)
    (hw : Visit (trans) .D .E .E ((v)) w)
    (hx : Visit (trans) .D .E .E (app [true, false] (w)) x) : Pass (trans) .F .E false (app [true, false, true, false] u) (app [true, false] x) := by
  exact fun R => (Rch.trans (c' := ⟨(u), cons false (app [false, false, false, false] R), .D⟩) ⟨4, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, false] R)) <|
      (Rch.trans (c' := ⟨(v), cons false (app [false, true, false, false] R), .D⟩) ⟨5, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, false] R)) <|
      (Rch.trans (c' := ⟨app [true, false] (w), cons false (app [false, true] R), .D⟩) ⟨9, rfl⟩ <|
      Rch.trans (hx.e (app [false, true] R)) ⟨4, rfl⟩)))

set_option maxRecDepth 4000 in
theorem pn : Pass (trans) .F .E false (blank) (app [true, false, true] blank) := by
  have r : Pass (trans) .F .E false (app [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    fun R => ⟨11, rfl⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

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


/-- What a run into a clean word from state F does. -/
theorem pass (l : List Tok) (g : G V l) :
    (∃ r, Pass (trans) .F .E false (word l) r ∧ All V (z r)) ∨ ∃ r, Pass (trans) .F .B true (word l) r ∧ All V (o r) := by
  induction l with
  | nil => exact .inl ⟨_, pn, (all_word B [.d0, .d2]).cast (by simp [word, tk, Tok.cells, cons_false_blank])⟩
  | cons t u ih =>
    have p := g.2.1.p.1
    cases t with
    | d0 =>
      rcases ih g.2.1 with ⟨r, h, a⟩ | ⟨r, h, a⟩
      · exact .inl ⟨_, p0E h, a.tk B .d0⟩
      · exact .inl ⟨_, p0B h, a.tk B .d0⟩
    | d1 =>
      obtain ⟨x, h, a⟩ := (p.z B).next
      exact .inl ⟨_, p1 h, a.tk B .d0⟩
    | d2 =>
      obtain ⟨x, h, a⟩ := (all_word B u).next
      exact .inr ⟨_, p2 h, a.tk B .sep⟩
    | sep =>
      obtain ⟨x, h, a⟩ := (g.2.2 rfl 2).2.next
      exact .inl ⟨_, ps (visit₁ B u) (visit B u 1) h, a.tk B .d0⟩

theorem a1 : A1 V := by
  intro l g
  rcases pass l g with ⟨r, h, a⟩ | ⟨r, h, a⟩
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fE h h')
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fB h h')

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

end H2327.Front
