import Push
import TM.FrontRun
import TM.FrontStop

/-!
# 1RB0LE_1LC0RE_0RA0LD_1LA1LF_0LC0RA_0LE---: a round from a clean word never halts

An instance of `tools/lean/TM/Front.lean`, written by `tools/py/bbtools/front.py`.  A word is clean if it is made of the
digits `010`, `110`, `100` and the separator `1010`, with blank tape behind.  Kernel only.
-/

namespace H61234.Front

open TM TM.Push TM.Front H61234.Push

/-- One visit, in at least `k` steps. -/
abbrev V : Nat → Tape → Tape → Prop := Visit (trans) .D .E .A

theorem t0 {u : Tape} : V (1) (app [false, true, false] u) (app [true, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, by decide, rfl⟩⟩

theorem t1 {u : Tape} : V (1) (app [true, true, false] u) (app [true, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨5, by decide, rfl⟩⟩

theorem t2 {u v : Tape} {kv : Nat}
    (hv : V kv ((u)) v) : V (kv) (app [true, false, false] u) (app [false, true, false] v) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  · exact ⟨.A, .inr rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, true] R)) ⟨5, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.A, .inr rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, true, true] R), .D⟩) ⟨7, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, true] R)) ⟨3, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩

theorem ts {u v w : Tape} {kv kw : Nat}
    (hv : V kv ((u)) v)
    (hw : V kw ((v)) w) : V (kv + kw) (app [true, false, true, false] u) (app [true, false, true, false] w) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  all_goals obtain ⟨_, rfl | rfl, hw⟩ := hw
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true] R), .D⟩) ⟨4, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩)) : Rch _ _ _ _).le (by omega)⟩

theorem zr {u : Tape} : V (1) (app [false] u) (app [true] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨3, by decide, rfl⟩⟩

theorem o1 {u : Tape} : V (1) (app [true, true, true, false] u) (app [true, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨5, by decide, rfl⟩⟩

theorem o2 {u : Tape} : V (1) (app [true, true, false, false] u) (app [true, false, false, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨5, by decide, rfl⟩⟩

theorem os {u : Tape} : V (1) (app [true, true, false, true, false] u) (app [true, false, false, true, false] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨5, by decide, rfl⟩⟩

set_option maxRecDepth 4000 in
theorem fb : V (1) (app [true, false, true, true, false] blank) (word [.sep, .d1, .d2]) := by
  have r : V (1) (app [true, false, true, true, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) (app [true, false, true, false, true, true, false, true, false, false, false, false, false, false, false, false, false, false, false, false, false] blank) :=
    ⟨.E, .inl rfl, fun R => ⟨33, by decide, rfl⟩⟩
  simpa [word, tk, Tok.cells, cons_false_blank] using r

theorem fd0 {u v w x : Tape} {kv kw kx : Nat}
    (hv : V kv ((u)) v)
    (hw : V kw ((v)) w)
    (hx : V kx (app [true, false, true, false] (w)) x) : V (kv + kw + kx) (app [true, false, true, true, false, false, true, false] u) (app [true, false, true, false] x) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  all_goals obtain ⟨_, rfl | rfl, hw⟩ := hw
  all_goals obtain ⟨_, rfl | rfl, hx⟩ := hx
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨13, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨13, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨11, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨5, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨11, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨13, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨13, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨11, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨(u), cons false (app [false, false, false, true, false, false, false, true] R), .D⟩) ⟨8, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, false, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨(v), cons false (app [false, true, false, true, false, false, false, true] R), .D⟩) ⟨3, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hw (app [false, true, false, true, false, false, false, true] R)) <|
      (Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (w), cons false (app [false, true, false, true] R), .D⟩) ⟨11, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hx (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩))) : Rch _ _ _ _).le (by omega)⟩

theorem fd1 {u v : Tape} {kv : Nat}
    (hv : V kv (app [true, false, true, false] (u)) v) : V (kv) (app [true, false, true, true, false, true, true, false] u) (app [true, false, true, false] v) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨14, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨app [true, false, true, false] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨14, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩

theorem fd2 {u : Tape} : V (1) (app [true, false, true, true, false, true, false, false] u) (app [true, false, true, false, false, true, false, true] u) := by
  exact ⟨.E, .inl rfl, fun R => ⟨35, by decide, rfl⟩⟩

theorem fsep {u v : Tape} {kv : Nat}
    (hv : V kv (app [true, false, false, true, false] (u)) v) : V (kv) (app [true, false, true, true, false, true, false, true, false] u) (app [true, false, true, false] v) := by
  obtain ⟨_, rfl | rfl, hv⟩ := hv
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨app [true, false, false, true, false] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨14, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨8, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩
  · exact ⟨.E, .inl rfl, fun R => ((Rch.trans (j := 0) (c' := ⟨app [true, false, false, true, false] (u), cons false (app [false, true, false, true] R), .D⟩) ⟨14, Nat.zero_le _, rfl⟩ <|
      Rch.trans (hv (app [false, true, false, true] R)) ⟨6, Nat.zero_le _, rfl⟩) : Rch _ _ _ _).le (by omega)⟩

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
  | nil => exact (all_word B [.sep, .d1, .d2]).step (fb.le (Nat.zero_le _))
  | cons t u =>
    have p := g.2.1.p.1
    obtain ⟨v, hv, av⟩ := (all_word B u).next
    obtain ⟨w, hw, aw⟩ := av.next
    obtain ⟨x, hx, ax⟩ := aw.next
    obtain ⟨y, hy, ay⟩ := ax.next
    cases t with
    | d0 =>
      obtain ⟨s, hs, as⟩ := (aw.tk B .sep).next
      exact (as.tk B .sep).step (fd0 hv hw hs)
    | d1 =>
      obtain ⟨s, hs, as⟩ := ((all_word B u).tk B .sep).next
      exact (as.tk B .sep).step (fd1 hs)
    | d2 => exact ((p.1.tk B .d0).tk B .sep).step (fd2.le (Nat.zero_le _))
    | sep =>
      obtain ⟨s, hs, as⟩ := (p.2.tk B .d2).next
      exact (as.tk B .sep).step (fsep hs)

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
  fun h => not_halts_of_clean (trans) rows (.inl rfl) base a1 start H h

/-! ## The rounds as arithmetic -/

/-- What the table does with the front at a digit 1. -/
abbrev one : One := oneD 2 [.d1, .d2]

theorem one_ok : one.Ok V :=
  by
  refine oneD_ok cbase fb (fun h => ?_) (fun h => fd1 h) (fun _ => fd2) fun h => fsep h
  rw [Nat.add_comm] at h
  obtain ⟨j, k, v, f, h, l⟩ := h.pop
  obtain ⟨j', k', w, f', h, l'⟩ := h.pop
  exact ⟨j + j', k', w, h, by omega, fun g => fd0 f f' g⟩

/-- **If the program on digits and separators never stops, this machine never halts from blank tape.** -/
theorem not_halts_of_program (H : ∀ k, ∃ f, (runs one f k [.d2] 0).isSome) : ¬ HaltsFromBlank :=
  fun h => not_halts_of_runs rows (.inl rfl) cbase one_ok start H h

/-- The kernel runs 200 rounds: **the machine is still running after `10 ^ 108` steps.** -/
theorem runs_long : ∃ c, TM.steps trans (10 ^ 108) (blankCfg .A) = some c :=
  runs_bound rows (.inl rfl) cbase one_ok start (k := 200) (f := 10000) (by decide +kernel)

/-! ## Where the program can stop (`tools/lean/TM/FrontStop.lean`) -/

/-- **If this machine halts, some round of the program stops**, after `k` complete rounds. -/
theorem stop_of_halts (h : HaltsFromBlank) : ∃ k l, Reach one [.d2] k l ∧ Stops one ⟨.F, 1, l⟩ :=
  halts_stops rows (.inl rfl) cbase one_ok (oneD_any _ _) start h

/-- **What a stop in a word of digits needs**: the word is some 0s, a middle piece (nothing, or a digit 1 and an `x` with
`XC x`), 2s, a digit 0 or 1 where the program stops, and a rest; and fewer than `3 ^ k` visits arrive, where `k` is the number
of digits before that 0 or 1. -/
theorem stop_shape {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l⟩) :
    ∃ i m b v, (m = [] ∨ ∃ x, XC x ∧ m = .d1 :: x) ∧ Twos b v ∧ l = List.replicate i .d0 ++ (m ++ v) ∧
      n < 3 ^ (i + m.length + b) :=
  h.shape (oneD_shape _ _) hl

/-- **A word of digits that ends in 2 stops the program only if few visits arrive**: fewer than `3 ^ (d - 2)` for `d` digits. -/
theorem stop_few {l : List Tok} (hl : .sep ∉ l) {n : Nat} (h : Stops one ⟨.F, n, l ++ [.d2]⟩) : 3 * n < 3 ^ l.length :=
  h.few (oneD_shape _ _) hl

end H61234.Front
