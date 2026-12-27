import Push
import TM.FrontRun
import TM.FrontStop

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RE_1LA---: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H60779.Front

open TM TM.Push TM.Front H60779.Push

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

set_option maxRecDepth 4000 in
theorem fb : V (1) (app [true, false, true, true, false] blank) (word [.sep, .d1]) := by
  have r : V (1) (app [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    ⟨.E, .inl rfl, fun R => ⟨25, by decide, rfl⟩⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

theorem fd0 {u : Tape} : V (1) (app [true, false, true, true, false, false, true, false] u) (app [true, false, true, false, true, true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨25, by decide, rfl⟩⟩

theorem fd1 {u : Tape} : V (1) (app [true, false, true, true, false, true, true, false] u) (app [true, false, true, false, true, true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨29, by decide, rfl⟩⟩

theorem fd2 {u v : Tape} {kv : Nat}
    (hv : V kv ((u)) v) : V (kv) (app [true, false, true, true, false, true, false, false] u) (app [true, false, true, false, true, false, true, false] v) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, true, true, true, false, false, false, true] R), .D⟩) ⟨12, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, true, true, true, false, false, false, true] R)) ⟨22, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩

theorem fsep {u v w : Tape} {kv kw : Nat}
    (hv : V kv ((u)) v)
    (hw : V kw ((v)) w) : V (kv + kw) (app [true, false, true, true, false, true, false, true, false] u) (app [true, false, true, false, true, true, false, true, false] w) := by
  exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, true, false, false, false, true] R), .D⟩) ⟨9, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv.e (app [false, false, false, true, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, true, false, false, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw.e (app [false, true, false, true, true, false, false, false, true] R)) ⟨25, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩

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


theorem a1 : A1 (V 0) := by
  intro l g
  cases l with
  | nil => exact (all_word B [.sep, .d1]).step (fb.le (Nat.zero_le _))
  | cons t u =>
    have p := g.2.1.p.1
    obtain ⟨v, hv, av⟩ := (all_word B u).next
    obtain ⟨w, hw, aw⟩ := av.next
    obtain ⟨x, hx, ax⟩ := aw.next
    obtain ⟨y, hy, ay⟩ := ax.next
    cases t with
    | d0 => exact ((((all_word B u).tk B .sep).step (B.o1 _)).tk B .sep).step (fd0.le (Nat.zero_le _))
    | d1 => exact (((p.z B).tk B .d1).tk B .sep).step (fd1.le (Nat.zero_le _))
    | d2 => exact ((av.tk B .sep).tk B .sep).step (fd2 hv)
    | sep =>
      have q := (g.2.2 rfl 2).2
      exact ((q.tk B .d1).tk B .sep).step (fsep (visit₁ B u) (visit B u 1))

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
abbrev one : One := oneE

theorem one_ok : one.Ok V :=
  oneE_ok cbase (visit B) fb (fun _ => fd0) (fun _ => fd1) (fun h => fd2 h) fun h h' => fsep h h'

/-- **If the program on digits and separators never stops, this machine never halts from blank tape.** -/
theorem not_halts_of_program (H : ∀ k, ∃ f, (runs one f k [.d2] 0).isSome) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_runs rows (.inr rfl) cbase one_ok start H h

/-- The kernel runs 200 rounds: **the machine is still running after `10 ^ 111` steps.** -/
theorem runs_long : ∃ c, TM.steps trans (10 ^ 111) (blankCfg .A) = some c :=
  runs_bound rows (.inr rfl) cbase one_ok start (k := 200) (f := 10000) (by decide +kernel)

/-! ## Where the program can stop (`tools/lean/TM/FrontStop.lean`) -/

/-- **If this machine halts, some round of the program stops**, after `k` complete rounds. -/
theorem stop_of_halts (h : HaltsFromBlank) : ∃ k l, Reach one [.d2] k l ∧ Stops one ⟨.F, 1, l⟩ :=
  halts_stops rows (.inr rfl) cbase one_ok oneE_any start h

/-- **What a stop in a word of digits needs**: the word is some 0s, a middle piece (nothing, or a digit 1 and an `x` with
`XE x`), 2s, a digit 0 or 1 where the program stops, and a rest; and fewer than `3 ^ k` visits arrive, where `k` is the number
of digits before that 0 or 1. -/
theorem stop_shape {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l⟩) :
    ∃ i m b v, (m = [] ∨ ∃ x, XE x ∧ m = .d1 :: x) ∧ Twos b v ∧ l = List.replicate i .d0 ++ (m ++ v) ∧
      n < 3 ^ (i + m.length + b) :=
  h.shape oneE_shape hl

/-- **A word of digits that ends in 2 stops the program only if few visits arrive**: fewer than `3 ^ (d - 2)` for `d` digits. -/
theorem stop_few {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l ++ [.d2]⟩) : 3 * n < 3 ^ l.length :=
  h.few oneE_shape hl

end H60779.Front
