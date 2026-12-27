import Machine

/-!
# 1RB---_1RC1RF_1LD1RA_1LB0LE_1LF1LF_0RB0LD: one round as a map on binary words

At the start of a round B is on the first cell of a binary word `w`, with blank tape on both sides.  Going right the
head reads `w` in the pieces `1 0` and `0 1 0` up to the first `1 1` or `0 0`, where it turns (`0 1 1` halts).  On the
way back it rewrites the pieces, from right to left, in one of two states:

| piece | in E | in D |
|---|---|---|
| turn `1 1`, `0 0` | becomes `0 0`, `0 1`, and the way back starts in E | |
| `0 1 0` | `0 0 1`, stays in E | `0 1 0`, stays in D |
| `1 0` | `0 1`, goes to D | `0 0`, goes to E |

At the left end it writes `1` (E) or `0 1` (D) in front, and the next round starts there.  `pass` is this map for every
word, `next` the whole round.  `halts_iff_word`: the machine halts from blank tape if and only if the iteration of
`next` from the word `1 0 1` meets a word that is a product of the pieces `1 0`, `0 1 0` followed by `0 1 1`.
-/

namespace H83770

open TM

/-- A word with blank tape behind it. -/
def enc (w : List Bool) : Tape := app w blank

theorem enc_blank : enc [] = cons false (cons false blank) := by
  rw [cons_false_blank, cons_false_blank]; rfl

/-- The way right and back: the rewritten word and the state on the way back (`true` for E, `false` for D). -/
def pass : List Bool → Option (List Bool × Bool)
  | [] => some ([false, true], true)
  | [false] => some ([false, true], true)
  | [true] => some ([false, true, false, true], false)
  | [false, true] => some ([false, false, true, false, true], true)
  | true :: true :: w => some (false :: false :: w, true)
  | false :: false :: w => some (false :: true :: w, true)
  | true :: false :: w =>
    match pass w with
    | some (v, true) => some (false :: true :: v, false)
    | some (v, false) => some (false :: false :: v, true)
    | none => none
  | false :: true :: false :: w =>
    match pass w with
    | some (v, true) => some (false :: false :: true :: v, true)
    | some (v, false) => some (false :: true :: false :: v, false)
    | none => none
  | false :: true :: true :: _ => none

/-- One round on the word. -/
def next (w : List Bool) : Option (List Bool) :=
  match pass w with
  | some (v, true) => some (true :: v)
  | some (v, false) => some (false :: true :: v)
  | none => none

/-- The state on the way back. -/
def bk : Bool → St
  | true => .E
  | false => .D

/-- Reachable in at least one step. -/
def Rch1 (a b : Config) : Prop := ∃ n, steps (n + 1) a = some b

theorem Rch1.trans {a b c : Config} (h : Rch1 a b) (h' : Rch1 b c) : Rch1 a c := by
  obtain ⟨n, h⟩ := h; obtain ⟨m, h'⟩ := h'
  exact ⟨n + m + 1, steps_congr H83770.trans (a := (n + 1) + (m + 1)) (by omega) (steps_seq H83770.trans h h')⟩

theorem halts_back {a : Nat} {c c' : Config} (h : steps a c = some c') (hh : Halts trans c') : Halts trans c := by
  obtain ⟨n, d, h1, h2⟩ := hh
  exact ⟨a + n, d, steps_seq trans h h1, h2⟩

/-- The way back over a piece `1 0`. -/
theorem back10 (e : Bool) (L R : Tape) :
    Rch1 ⟨cons true L, cons false R, bk e⟩
      ⟨tail L, cons (L 0) (cons false (cons e R)), bk (!e)⟩ := by
  cases e with
  | true => exact ⟨1, rfl⟩
  | false => exact ⟨3, rfl⟩

/-- The way back over a piece `0 1 0`. -/
theorem back010 (e : Bool) (L R : Tape) :
    Rch1 ⟨cons true (cons true L), cons true R, bk e⟩
      ⟨tail L, cons (L 0) (cons false (cons (!e) (cons e R))), bk e⟩ := by
  cases e with
  | true => exact ⟨2, rfl⟩
  | false => exact ⟨2, rfl⟩

/-- What `pass` says about the machine: from B on the word to the cell left of it, for every tape on the left. -/
def Good (w : List Bool) : Option (List Bool × Bool) → Prop
  | some (v, e) => ∀ L : Tape, Rch1 ⟨L, enc w, .B⟩ ⟨tail L, cons (L 0) (enc v), bk e⟩
  | none => ∀ L : Tape, Halts trans ⟨L, enc w, .B⟩

theorem good_turn00 (R : Tape) (L : Tape) :
    Rch1 ⟨L, cons false (cons false R), .B⟩ ⟨tail L, cons (L 0) (cons false (cons true R)), .E⟩ := ⟨2, rfl⟩

theorem good_blank (w : List Bool) (h : enc w = blank) : Good w (some ([false, true], true)) := by
  intro L
  have key := good_turn00 blank L
  rw [cons_false_blank, cons_false_blank] at key
  rw [h]; exact key

theorem good10 {w : List Bool} {v : List Bool} {e : Bool} (h : Good w (some (v, e))) (L : Tape) :
    Rch1 ⟨L, cons true (cons false (enc w)), .B⟩ ⟨tail L, cons (L 0) (cons false (cons e (enc v))), bk (!e)⟩ := by
  have h1 : Rch1 ⟨L, cons true (cons false (enc w)), .B⟩ ⟨cons false (cons true L), enc w, .B⟩ := ⟨1, rfl⟩
  exact h1.trans ((h _).trans (back10 e L _))

theorem good010 {w : List Bool} {v : List Bool} {e : Bool} (h : Good w (some (v, e))) (L : Tape) :
    Rch1 ⟨L, cons false (cons true (cons false (enc w))), .B⟩
      ⟨tail L, cons (L 0) (cons false (cons (!e) (cons e (enc v)))), bk e⟩ := by
  have h1 : Rch1 ⟨L, cons false (cons true (cons false (enc w))), .B⟩
      ⟨cons true (cons true (cons true L)), enc w, .B⟩ := ⟨2, rfl⟩
  exact h1.trans ((h _).trans (back010 e L _))

/-- **`pass` is the machine**, for every word. -/
theorem pass_good : ∀ w, Good w (pass w)
  | [] => good_blank _ rfl
  | [false] => good_blank _ cons_false_blank
  | [true] => by
    intro L
    have := good10 (good_blank [] rfl) L
    rwa [show enc [] = blank from rfl, cons_false_blank] at this
  | [false, true] => by
    intro L
    have := good010 (good_blank [] rfl) L
    rwa [show enc [] = blank from rfl, cons_false_blank] at this
  | true :: true :: w => fun _ => ⟨2, rfl⟩
  | false :: false :: w => fun L => good_turn00 (enc w) L
  | true :: false :: w => by
    have ih := pass_good w
    unfold pass
    generalize pass w = r at ih
    rcases r with _ | ⟨v, _ | _⟩
    · intro L; exact halts_back (a := 2) rfl (ih _)
    · exact good10 ih
    · exact good10 ih
  | false :: true :: false :: w => by
    have ih := pass_good w
    unfold pass
    generalize pass w = r at ih
    rcases r with _ | ⟨v, _ | _⟩
    · intro L; exact halts_back (a := 3) rfl (ih _)
    · exact good010 ih
    · exact good010 ih
  | false :: true :: true :: w => fun _ => ⟨2, _, rfl, rfl⟩

/-- The start of a round. -/
def cfg (w : List Bool) : Config := ⟨blank, enc w, .B⟩

theorem next_run {w v : List Bool} (h : next w = some v) : Rch1 (cfg w) (cfg v) := by
  have hg := pass_good w
  unfold next at h
  generalize pass w = r at h hg
  rcases r with _ | ⟨u, _ | _⟩
  · cases h
  · cases h
    have h1 : Rch1 ⟨blank, cons false (enc u), .D⟩ ⟨blank, cons false (cons true (enc u)), .B⟩ := ⟨0, rfl⟩
    exact (hg blank).trans h1
  · cases h
    have h1 : Rch1 ⟨blank, cons false (enc u), .E⟩ ⟨cons false blank, cons true (enc u), .B⟩ := ⟨1, rfl⟩
    rw [cons_false_blank] at h1
    exact (hg blank).trans h1

theorem next_halt {w : List Bool} (h : next w = none) : Halts trans (cfg w) := by
  have hg := pass_good w
  unfold next at h
  generalize pass w = r at h hg
  rcases r with _ | ⟨u, _ | _⟩
  · exact hg blank
  · cases h
  · cases h

/-- `n` rounds. -/
def iter : Nat → List Bool → Option (List Bool)
  | 0, w => some w
  | n + 1, w => (next w).bind (iter n)

/-- **Halts iff the word map stops**, from any word. -/
theorem halts_iff_iter (w : List Bool) : Halts trans (cfg w) ↔ ∃ n, iter n w = none := by
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    have hr : ∀ n (u : List Bool), (∃ t, iter n u = some t) → ∃ m c, n ≤ m ∧ steps m (cfg u) = some c := by
      intro n
      induction n with
      | zero => intro u _; exact ⟨0, _, Nat.le_refl _, rfl⟩
      | succ n ih =>
        intro u ⟨t, ht⟩
        unfold iter at ht
        cases e : next u with
        | none => rw [e] at ht; cases ht
        | some v =>
          rw [e] at ht
          obtain ⟨a, ha⟩ := next_run e
          obtain ⟨m, c, hm, hc⟩ := ih v ⟨t, ht⟩
          exact ⟨a + 1 + m, c, by omega, steps_seq trans ha hc⟩
    refine not_halts_of_forall trans ?_ hh
    intro n
    have hs : ∃ t, iter n w = some t := by
      cases e : iter n w with
      | none => exact absurd ⟨n, e⟩ hno
      | some t => exact ⟨t, rfl⟩
    obtain ⟨m, c, hm, hc⟩ := hr n w hs
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    exact steps_le trans hc
  · intro ⟨n, hn⟩
    induction n generalizing w with
    | zero => cases hn
    | succ n ih =>
      unfold iter at hn
      cases e : next w with
      | none => exact next_halt e
      | some t =>
        rw [e] at hn
        obtain ⟨a, ha⟩ := next_run e
        exact halts_back ha (ih t hn)

/-- The first round from blank tape starts after 6 steps, on `1 0 1`. -/
theorem start_run : ∃ n, steps n init = some (cfg [true, false, true]) := by
  have h1 : steps 1 init = some ⟨cons true blank, enc [], .B⟩ := rfl
  obtain ⟨m, h2⟩ := pass_good [] (cons true blank)
  have h3 : steps 2 ⟨blank, cons true (enc [false, true]), .E⟩
      = some ⟨cons false blank, enc [true, false, true], .B⟩ := rfl
  rw [cons_false_blank] at h3
  exact ⟨_, steps_seq trans h1 (steps_seq trans h2 h3)⟩

/-- **The machine halts from blank tape if and only if the word map, iterated from `1 0 1`, stops.** -/
theorem halts_iff_word : HaltsFromBlank ↔ ∃ n, iter n [true, false, true] = none := by
  rw [← halts_iff_iter]
  obtain ⟨m, hm⟩ := start_run
  constructor
  · intro hh
    refine Classical.byContradiction fun hno => ?_
    refine not_halts_of_forall trans ?_ hh
    intro n
    obtain ⟨c, e⟩ := all_steps_of_not_halts trans hno n
    exact steps_le trans (steps_congr trans (a := m + n) (by omega : m + n = n + m) (steps_seq trans hm e))
  · intro hh; exact halts_back hm hh

/-- **The words at which the machine halts**: pieces `1 0` and `0 1 0`, then `0 1 1`. -/
inductive Stop : List Bool → Prop
  | here (w) : Stop (false :: true :: true :: w)
  | ten {w} : Stop w → Stop (true :: false :: w)
  | dot {w} : Stop w → Stop (false :: true :: false :: w)

theorem stop_iff : ∀ w, pass w = none ↔ Stop w
  | [] => ⟨fun h => (by cases h), fun h => by cases h⟩
  | [false] => ⟨fun h => (by cases h), fun h => by cases h⟩
  | [true] => ⟨fun h => (by simp [pass] at h), fun h => by cases h⟩
  | [false, true] => ⟨fun h => (by simp [pass] at h), fun h => by cases h⟩
  | true :: true :: w => ⟨fun h => (by simp [pass] at h), fun h => by cases h⟩
  | false :: false :: w => ⟨fun h => (by simp [pass] at h), fun h => by cases h⟩
  | true :: false :: w => by
    have ih := stop_iff w
    unfold pass
    generalize pass w = r at ih
    rcases r with _ | ⟨v, _ | _⟩
    · exact ⟨fun _ => .ten (ih.1 rfl), fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => by cases h with | ten h => cases ih.2 h⟩
    · exact ⟨fun h => (by cases h), fun h => by cases h with | ten h => cases ih.2 h⟩
  | false :: true :: false :: w => by
    have ih := stop_iff w
    unfold pass
    generalize pass w = r at ih
    rcases r with _ | ⟨v, _ | _⟩
    · exact ⟨fun _ => .dot (ih.1 rfl), fun _ => rfl⟩
    · exact ⟨fun h => (by cases h), fun h => by cases h with | dot h => cases ih.2 h⟩
    · exact ⟨fun h => (by cases h), fun h => by cases h with | dot h => cases ih.2 h⟩
  | false :: true :: true :: w => ⟨fun _ => .here w, fun _ => by simp [pass]⟩

end H83770
