import Push
import TM.FrontRun
import TM.FrontStop

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_0LA---: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H2327.Front

open TM TM.Push TM.Front H2327.Push

/-- One visit, in at least `k` steps. -/
abbrev V : Nat → Tape → Tape → Prop := Visit (trans) .D .E .E

theorem t0 {u : Tape} : V (1) (app [false, true, false] u) (app [true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, by decide, rfl⟩⟩

theorem t1 {u : Tape} : V (1) (app [true, true, false] u) (app [true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, by decide, rfl⟩⟩

theorem t2 {u v : Tape} {kv : Nat}
    (hv : V kv ((u)) v) : V (kv) (app [true, false, false] u) (app [false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true] R)) ⟨5, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩

theorem ts {u v w : Tape} {kv kw : Nat}
    (hv : V kv ((u)) v)
    (hw : V kw ((v)) w) : V (kv + kw) (app [true, false, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩

theorem zr {u : Tape} : V (1) (app [false] u) (app [true] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, by decide, rfl⟩⟩

theorem o1 {u : Tape} : V (1) (app [true, true, true, false] u) (app [true, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, by decide, rfl⟩⟩

theorem o2 {u : Tape} : V (1) (app [true, true, false, false] u) (app [true, false, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, by decide, rfl⟩⟩

theorem os {u : Tape} : V (1) (app [true, true, false, true, false] u) (app [true, false, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨7, by decide, rfl⟩⟩

theorem fE {u v w : Tape} {kv kw : Nat}
    (hv : Pass (trans) .F .E false kv ((u)) v)
    (hw : V kw (app [false] (v)) w) : V (kv + kw) (app [true, false, true, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [true, false, false, false, true] R), .F⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [false] (v), cons false (app [false, true, false, true] R), .D⟩) ⟨6, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩

theorem fB {u v w : Tape} {kv kw : Nat}
    (hv : Pass (trans) .F .B true kv ((u)) v)
    (hw : V kw (app [true] (v)) w) : V (kv + kw) (app [true, false, true, true, false] u) (app [true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [true, false, false, false, true] R), .F⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true] (v), cons false (app [false, true, false, true] R), .D⟩) ⟨6, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩

theorem p0E {u v : Tape} {kv : Nat}
    (hv : Pass (trans) .F .E false kv ((u)) v) : Pass (trans) .F .E false (kv) (app [false, true, false] u) (app [true, false, false] v) := by
  exact fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [true, false, true] R), .F⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [true, false, true] R)) ⟨5, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)

theorem p0B {u v : Tape} {kv : Nat}
    (hv : Pass (trans) .F .B true kv ((u)) v) : Pass (trans) .F .E false (kv) (app [false, true, false] u) (app [true, false, true] v) := by
  exact fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [true, false, true] R), .F⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [true, false, true] R)) ⟨5, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)

theorem p1 {u v : Tape} {kv : Nat}
    (hv : V kv (app [false] (u)) v) : Pass (trans) .F .E false (kv) (app [true, true, false] u) (app [true, false] v) := by
  exact fun R => ((Rch.trans (j := 0) (c' := ⟨app [false] (u), cons false (app [false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, true] R)) ⟨4, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)

theorem p2 {u v : Tape} {kv : Nat}
    (hv : V kv ((u)) v) : Pass (trans) .F .B true (kv) (app [true, false, false] u) (app [false, true, false] v) := by
  exact fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, true, false] R), .D⟩) ⟨7, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, false] R)) ⟨7, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)

theorem ps {u v w x : Tape} {kv kw kx : Nat}
    (hv : V kv ((u)) v)
    (hw : V kw ((v)) w)
    (hx : V kx (app [true, false] (w)) x) : Pass (trans) .F .E false (kv + kw + kx) (app [true, false, true, false] u) (app [true, false] x) := by
  exact fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, false] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, false] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, false] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, false] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false] (w), cons false (app [false, true] R), .D⟩) ⟨9, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx.e (app [false, true] R)) ⟨4, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)

set_option maxRecDepth 4000 in
theorem pn : Pass (trans) .F .E false (1) (blank) (app [true, false, true] blank) := by
  have r : Pass (trans) .F .E false (1) (app [false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    fun R => ⟨11, by decide, rfl⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

theorem base : Base (V 0) where
  t0 _ := t0.le (Nat.zero_le _)
  t1 _ := t1.le (Nat.zero_le _)
  t2 h := t2 h
  ts h h' := ts h h'
  z _ := zr.le (Nat.zero_le _)
  o0 h h' := ts h h'
  o1 _ := o1.le (Nat.zero_le _)
  o2 _ := o2.le (Nat.zero_le _)
  os _ := os.le (Nat.zero_le _)

abbrev B := base

/-- The same rules with their steps. -/
theorem cbase : CBase V where
  pos := Visit.pos (by decide) (by decide)
  t0 _ := t0
  t1 _ := t1
  t2 h := t2 h
  ts h h' := ts h h'
  z _ := zr
  o1 _ := o1


/-- What a run into a clean word from state F does. -/
theorem pass (l : List Tok) (g : G (V 0) l) :
    (∃ r, Pass (trans) .F .E false 0 (word l) r ∧ All (V 0) (z r)) ∨ ∃ r, Pass (trans) .F .B true 0 (word l) r ∧ All (V 0) (o r) := by
  induction l with
  | nil => exact .inl ⟨_, pn.le (Nat.zero_le _), (all_word B [.d0, .d2]).cast (by simp [word, tk, Tok.cells, cons_false_blank])⟩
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

theorem a1 : A1 (V 0) := by
  intro l g
  rcases pass l g with ⟨r, h, a⟩ | ⟨r, h, a⟩
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fE h h')
  · obtain ⟨x, h', a⟩ := a.next
    exact (a.tk B .sep).step (fB h h')

/-- **A round that starts from a clean word ends.** -/
theorem round_ends (l : List Tok) : ∃ y, V 0 (a (word l)) y :=
  let ⟨y, h, _⟩ := (front B a1 l).next
  ⟨y, h⟩

theorem start : TM.steps (trans) 8 (blankCfg .A) = some (cfg .A (word [.d2])) := by
  have e : word [.d2] = y₀ := by simp [word, tk, Tok.cells, y₀, cons_false_blank]
  rw [e]; exact Push.start

/-- **If every round leaves a clean word, this machine never halts from blank tape**: a halt needs a round, starting from
a clean word, that leaves a word with cells out of step. -/
theorem not_halts_of_clean_rounds (H : ∀ k y, Rounds (V 0) (word [.d2]) k y → ∃ l, y = word l) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_clean (trans) rows (.inr rfl) base a1 start H h

/-! ## The rounds as arithmetic -/

/-- What the table does with the front at a digit 1. -/
abbrev one : One := oneG

theorem one_ok : one.Ok V :=
  oneG_ok cbase (visit B) (fun h h' => fE h h') (fun h h' => fB h h') (fun h => p0E h) (fun h => p0B h)
    (fun h => p1 h) (fun h => p2 h) (fun h h' h'' => ps h h' h'') pn (by simp [word, tk, Tok.cells, cons_false_blank])

/-- **If the program on digits and separators never stops, this machine never halts from blank tape.** -/
theorem not_halts_of_program (H : ∀ k, ∃ f, (runs one f k [.d2] 0).isSome) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_runs rows (.inr rfl) cbase one_ok start H h

/-- The kernel runs 200 rounds: **the machine is still running after `10 ^ 110` steps.** -/
theorem runs_long : ∃ c, TM.steps trans (10 ^ 110) (blankCfg .A) = some c :=
  runs_bound rows (.inr rfl) cbase one_ok start (k := 200) (f := 10000) (by decide +kernel)

/-! ## Where the program can stop (`tools/lean/TM/FrontStop.lean`) -/

/-- **If this machine halts, some round of the program stops**, after `k` complete rounds. -/
theorem stop_of_halts (h : HaltsFromBlank) : ∃ k l, Reach one [.d2] k l ∧ Stops one ⟨.F, 1, l⟩ :=
  halts_stops rows (.inr rfl) cbase one_ok oneG_any start h

/-- **What a stop in a word of digits needs**: the word is some 0s, a middle piece (nothing, or a digit 1 and an `x` with
`XG x`), 2s, a digit 0 or 1 where the program stops, and a rest; and fewer than `3 ^ k` visits arrive, where `k` is the number
of digits before that 0 or 1. -/
theorem stop_shape {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l⟩) :
    ∃ i m b v, (m = [] ∨ ∃ x, XG x ∧ m = .d1 :: x) ∧ Twos b v ∧ l = List.replicate i .d0 ++ (m ++ v) ∧
      n < 3 ^ (i + m.length + b) :=
  h.shape oneG_shape hl

/-- **A word of digits that ends in 2 stops the program only if few visits arrive**: fewer than `3 ^ (d - 2)` for `d` digits. -/
theorem stop_few {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l ++ [.d2]⟩) : 3 * n < 3 ^ l.length :=
  h.few oneG_shape hl

end H2327.Front
