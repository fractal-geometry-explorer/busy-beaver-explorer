import MirrorStage
import TM.ListFrame

/-! # One round of the run is one map of the left side

Table 1RB0LE_1LC0RE_0RA0LD_1LA1RB_0LC0RF_0LC---, the mirror of 1RB0LD_0LC0RE_1LA0RD_0RB0LF_1RC1LA_0RB--- with
states renamed.  Written by hand; kernel only.

A *visit* to the left tape `y` (`Vis1 y y'`): the head is in D on the 0 next to `y`, and when it first leaves that 0 to
the right, in E or F, the tape `y` has become `y'`.  With a visit counted as one move, a round of the run is a fixed list
of moves, the same for every `y`:

* from `cfgA y` (the right side is `011000101` and blank, the left side `HEAD y`) to `cfgB y'`: three visits;
* from `cfgB y` (a right side of 44 cells, the left side just `y`) to `cfgA y'`: three visits to `10 y`.

`visit` computes a visit on words, by the rules `vis_0` ... `vis_10110`, and `next` a round from B to B: put `10` in
front and visit six times.  `not_halts_of_orbit`: if `next` can be repeated for ever from `z0`, this machine never halts
from blank tape; `halts_of_orbit`: if it comes to `halt`, it halts.  So the question is one about `next` alone. -/

namespace H55410M

open TM

/-! ## Runs on a known stretch of the left tape, blank on the right -/

/-- A step that never reads the unknown tape behind `l`. -/
def ostep : List Bool × List Bool × St → Option (List Bool × List Bool × St)
  | (l, r, q) => match trans q (r.headD false), l with
    | none, _ => none
    | some (w, .R, s), l => some (w :: l, r.tail, s)
    | some (_, .L, _), [] => none
    | some (w, .L, s), a :: l => some (l, a :: w :: r.tail, s)

def osteps : Nat → List Bool × List Bool × St → Option (List Bool × List Bool × St)
  | 0, c => some c
  | n + 1, c => match ostep c with
    | none => none
    | some d => osteps n d

/-- The configuration with the tape `z` behind the known stretch. -/
def on (z : Tape) (c : List Bool × List Bool × St) : Config := ⟨app c.1 z, app c.2.1 blank, c.2.2⟩

theorem ostep_sound (z : Tape) {c d : List Bool × List Bool × St} (h : ostep c = some d) :
    TM.step trans (on z c) = some (on z d) := by
  obtain ⟨l, r, q⟩ := c
  unfold TM.step
  simp only [on, app_head, app_tail]
  unfold ostep at h
  simp only at h
  split at h
  · cases h
  · rename_i e; cases h; simp only [e]; rfl
  · cases h
  · rename_i e; cases h; simp only [e]; rfl

theorem osteps_sound (z : Tape) : ∀ (n : Nat) {c d : List Bool × List Bool × St}, osteps n c = some d →
    steps n (on z c) = some (on z d)
  | 0, c, d, h => by cases h; rfl
  | n + 1, c, d, h => by
    simp only [osteps] at h
    cases e : ostep c with
    | none => rw [e] at h; cases h
    | some c' =>
      rw [e] at h
      exact (TM.steps_succ_of_step trans n (ostep_sound z e)).trans (osteps_sound z n h)

/-! ## A visit, and its rules -/

/-- A visit turns the left tape `y` into `y'`. -/
def Vis1 (y y' : Tape) : Prop := ∃ r, EF r ∧ LVis .D y r y'

/-- The machine halts in a visit to `y`. -/
def VisH (y : Tape) : Prop := ∀ (a : Bool) (R : Tape), TM.Halts trans ⟨y, cons false (cons a R), .D⟩

/-- A visit and the step after it, when the cell to the right is 0. -/
theorem Vis1.run {y y' : Tape} (h : Vis1 y y') (R : Tape) :
    ∃ t, steps t ⟨y, cons false (cons false R), .D⟩ = some ⟨y', cons false (cons false R), .C⟩ := by
  obtain ⟨r, hr, v⟩ := h
  obtain ⟨t, ht⟩ := v false R
  have h2 : steps 1 ⟨cons false y', cons false R, r⟩ = some ⟨y', cons false (cons false R), .C⟩ := by
    rw [ef_step hr]; rfl
  exact ⟨_, steps_seq trans ht h2⟩

theorem halts_of_run {t : Nat} {c d : Config} (h : steps t c = some d) (hd : TM.Halts trans d) : TM.Halts trans c :=
  (halts_iff_of_steps' (δ := trans) h).2 hd

theorem vis_0 (w : Tape) : Vis1 (cons false w) (cons true w) := ⟨.E, .inl rfl, fun _ _ => ⟨3, rfl⟩⟩

theorem vis_11 (w : Tape) : Vis1 (cons true (cons true w)) (cons true (cons false w)) :=
  ⟨.E, .inl rfl, fun _ _ => ⟨7, rfl⟩⟩

theorem vis_100 {w w1 : Tape} (h : Vis1 w w1) :
    Vis1 (cons true (cons false (cons false w))) (cons false (cons true (cons false w1))) := by
  obtain ⟨r, hr, v⟩ := h
  exact ⟨.F, .inr rfl, lv_d2 hr (lv_bounce _) v (lv_bounce _)⟩

theorem vis_1010 {w w1 w2 : Tape} (h : Vis1 w w1) (h' : Vis1 w1 w2) :
    Vis1 (cons true (cons false (cons true (cons false w)))) (cons true (cons false (cons true (cons false w2)))) := by
  obtain ⟨r, hr, v⟩ := h
  obtain ⟨r', hr', v'⟩ := h'
  exact ⟨.E, .inl rfl, lv_sep hr hr' v (lv_bounce _) v' (lv_bounce _)⟩

/-- The first part of a visit to `10110 w`: `w` is visited, and `10` and the new `w` are visited next. -/
theorem run_10110 {w w1 : Tape} (h : Vis1 w w1) (a : Bool) (R : Tape) : ∃ t,
    steps t ⟨cons true (cons false (cons true (cons true (cons false w)))), cons false (cons a R), .D⟩ =
      some ⟨cons true (cons false w1), cons false (cons false (cons true (cons true (cons a R)))), .D⟩ := by
  obtain ⟨t, ht⟩ := h.run (cons true (cons false (cons false (cons true (cons a R)))))
  have s0 : steps 7 ⟨cons true (cons false (cons true (cons true (cons false w)))), cons false (cons a R), .D⟩ =
      some ⟨w, cons false (cons false (cons true (cons false (cons false (cons true (cons a R)))))), .D⟩ := rfl
  have s1 : steps 8 ⟨w1, cons false (cons false (cons true (cons false (cons false (cons true (cons a R)))))), .C⟩ =
      some ⟨cons true (cons false w1), cons false (cons false (cons true (cons true (cons a R)))), .D⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans ht s1)⟩

theorem vis_10110 {w w1 u : Tape} (h : Vis1 w w1) (h' : Vis1 (cons true (cons false w1)) u) :
    Vis1 (cons true (cons false (cons true (cons true (cons false w))))) (cons false (cons true (cons false u))) := by
  refine ⟨.F, .inr rfl, fun a R => ?_⟩
  obtain ⟨t, ht⟩ := run_10110 h a R
  obtain ⟨t', ht'⟩ := h'.run (cons true (cons true (cons a R)))
  have s : steps 4 ⟨u, cons false (cons false (cons true (cons true (cons a R)))), .C⟩ =
      some ⟨cons false (cons false (cons true (cons false u))), cons a R, .F⟩ := rfl
  exact ⟨_, steps_seq trans ht (steps_seq trans ht' s)⟩

theorem vis_101110 {w w1 : Tape} (h : Vis1 w w1) :
    Vis1 (cons true (cons false (cons true (cons true (cons true (cons false w))))))
      (cons false (cons true (cons false (cons true (cons true (cons false w1)))))) := by
  refine ⟨.F, .inr rfl, fun a R => ?_⟩
  obtain ⟨t, ht⟩ := h.run (cons true (cons true (cons false (cons false (cons true (cons a R))))))
  have s0 : steps 10 ⟨cons true (cons false (cons true (cons true (cons true (cons false w))))),
      cons false (cons a R), .D⟩ = some ⟨w, cons false (cons false (cons true (cons true (cons false (cons false
        (cons true (cons a R))))))), .D⟩ := rfl
  have s1 : steps 17 ⟨w1, cons false (cons false (cons true (cons true (cons false (cons false (cons true
      (cons a R))))))), .C⟩ = some ⟨cons false (cons false (cons true (cons false (cons true (cons true
        (cons false w1)))))), cons a R, .F⟩ := rfl
  exact ⟨_, steps_seq trans s0 (steps_seq trans ht s1)⟩

/-! The same rules when the machine halts on the way. -/

/-- A halt in a visit at the end of a run. -/
theorem VisH.of_run {y : Tape} (h : VisH y) {t : Nat} {c : Config} {R : Tape}
    (hc : steps t c = some ⟨y, cons false R, .D⟩) : TM.Halts trans c := by
  refine halts_of_run hc ?_
  have := h (R 0) (tail R)
  rwa [← eq_cons' R] at this
where eq_cons' (X : Tape) : X = cons (X 0) (tail X) := by funext n; cases n <;> rfl

theorem visH_100 {w : Tape} (h : VisH w) : VisH (cons true (cons false (cons false w))) := fun a R =>
  h.of_run (t := 7) (R := cons false (cons true (cons true (cons a R)))) rfl

theorem visH_1010 {w : Tape} (h : VisH w) : VisH (cons true (cons false (cons true (cons false w)))) := fun a R =>
  h.of_run (t := 4) (R := cons false (cons false (cons false (cons true (cons a R))))) rfl

theorem visH_1010' {w w1 : Tape} (h : Vis1 w w1) (h' : VisH w1) :
    VisH (cons true (cons false (cons true (cons false w)))) := fun a R => by
  obtain ⟨t, ht⟩ := h.run (cons false (cons false (cons true (cons a R))))
  have s0 : steps 4 ⟨cons true (cons false (cons true (cons false w))), cons false (cons a R), .D⟩ =
      some ⟨w, cons false (cons false (cons false (cons false (cons true (cons a R))))), .D⟩ := rfl
  have s1 : steps 4 ⟨w1, cons false (cons false (cons false (cons false (cons true (cons a R))))), .C⟩ =
      some ⟨w1, cons false (cons false (cons true (cons false (cons true (cons a R))))), .D⟩ := rfl
  exact h'.of_run (steps_seq trans s0 (steps_seq trans ht s1))

theorem visH_10110 {w : Tape} (h : VisH w) :
    VisH (cons true (cons false (cons true (cons true (cons false w))))) := fun a R =>
  h.of_run (t := 7) (R := cons false (cons true (cons false (cons false (cons true (cons a R)))))) rfl

theorem visH_10110' {w w1 : Tape} (h : Vis1 w w1) (h' : VisH (cons true (cons false w1))) :
    VisH (cons true (cons false (cons true (cons true (cons false w))))) := fun a R => by
  obtain ⟨t, ht⟩ := run_10110 h a R
  exact h'.of_run ht

theorem visH_101110 {w : Tape} (h : VisH w) :
    VisH (cons true (cons false (cons true (cons true (cons true (cons false w)))))) := fun a R =>
  h.of_run (t := 10) (R := cons false (cons true (cons true (cons false (cons false (cons true (cons a R))))))) rfl

theorem visH_1011110 {w : Tape} (h : VisH w) :
    VisH (cons true (cons false (cons true (cons true (cons true (cons true (cons false w))))))) := fun a R =>
  h.of_run (t := 13)
    (R := cons false (cons true (cons true (cons true (cons false (cons false (cons true (cons a R)))))))) rfl

/-- `10 1111`: the machine halts. -/
theorem visH_1011110' {w w1 : Tape} (h : Vis1 w w1) :
    VisH (cons true (cons false (cons true (cons true (cons true (cons true (cons false w))))))) := fun a R => by
  obtain ⟨t, ht⟩ := h.run (cons true (cons true (cons true (cons false (cons false (cons true (cons a R)))))))
  have s0 : steps 13 ⟨cons true (cons false (cons true (cons true (cons true (cons true (cons false w)))))),
      cons false (cons a R), .D⟩ = some ⟨w, cons false (cons false (cons true (cons true (cons true (cons false
        (cons false (cons true (cons a R)))))))), .D⟩ := rfl
  exact halts_of_run (steps_seq trans s0 ht) ⟨4, _, rfl, rfl⟩

/-! ## A visit on words -/

/-- What a visit does: the new word, a halt, or `out` (out of fuel, or `10 11111`, which is not needed). -/
inductive Res where
  | ret (w : List Bool)
  | halt
  | out
  deriving DecidableEq, Repr

def Res.map (u : List Bool) : Res → Res
  | .ret w => .ret (u ++ w)
  | r => r

def Res.bind (r : Res) (f : List Bool → Res) : Res :=
  match r with
  | .ret w => f w
  | r => r

/-- One visit to a word with blank tape behind it. -/
def visit : Nat → List Bool → Res
  | 0, _ => .out
  | n + 1, x =>
    bif !x.headD false then .ret (true :: x.tail) else
    let x := x.tail
    bif x.headD false then .ret (true :: false :: x.tail) else
    let x := x.tail
    bif !x.headD false then (visit n x.tail).map [false, true, false] else
    let x := x.tail
    bif !x.headD false then ((visit n x.tail).bind (visit n)).map [true, false, true, false] else
    let x := x.tail
    bif !x.headD false then
      ((visit n x.tail).bind fun w => visit n (true :: false :: w)).map [false, true, false] else
    let x := x.tail
    bif !x.headD false then (visit n x.tail).map [false, true, false, true, true, false] else
    let x := x.tail
    bif !x.headD false then (visit n x.tail).bind fun _ => .halt else .out

/-- What a result says about the left tape `y`. -/
def Means (y : Tape) : Res → Prop
  | .ret w => Vis1 y (app w blank)
  | .halt => VisH y
  | .out => True

theorem app_uncons (x : List Bool) : app x blank = cons (x.headD false) (app x.tail blank) := by
  cases x with
  | nil => funext n; cases n <;> rfl
  | cons a x => rfl

theorem means_map {y y' : Tape} {r : Res} {u : List Bool} (h : Means y r)
    (h1 : ∀ w, Vis1 y w → Vis1 y' (app u w)) (h2 : VisH y → VisH y') : Means y' (r.map u) := by
  cases r with
  | ret w =>
    have := h1 _ h
    rw [← app_append'] at this
    exact this
  | halt => exact h2 h
  | out => trivial

theorem visit_sound : ∀ (n : Nat) (x : List Bool), Means (app x blank) (visit n x)
  | 0, _ => trivial
  | n + 1, x => by
    have ih := visit_sound n
    unfold visit
    rw [app_uncons x]
    cases x.headD false with
    | false => exact vis_0 _
    | true =>
    generalize x.tail = x
    dsimp only [cond, Bool.not]
    rw [app_uncons x]
    cases x.headD false with
    | true => exact vis_11 _
    | false =>
    generalize x.tail = x
    dsimp only [cond]
    rw [app_uncons x]
    cases x.headD false with
    | false => exact means_map (ih _) (fun _ h => vis_100 h) visH_100
    | true =>
    generalize x.tail = x
    dsimp only [cond, Bool.not]
    rw [app_uncons x]
    cases x.headD false with
    | false =>
      have h1 := ih x.tail
      dsimp only [cond, Bool.not]
      cases e : visit n x.tail with
      | out => trivial
      | halt => rw [e] at h1; exact visH_1010 h1
      | ret w =>
        rw [e] at h1
        exact means_map (ih w) (fun _ h => vis_1010 h1 h) (visH_1010' h1)
    | true =>
    generalize x.tail = x
    dsimp only [cond, Bool.not]
    rw [app_uncons x]
    cases x.headD false with
    | false =>
      have h1 := ih x.tail
      dsimp only [cond, Bool.not]
      cases e : visit n x.tail with
      | out => trivial
      | halt => rw [e] at h1; exact visH_10110 h1
      | ret w =>
        rw [e] at h1
        exact means_map (ih (true :: false :: w)) (fun _ h => vis_10110 h1 h) (visH_10110' h1)
    | true =>
    generalize x.tail = x
    dsimp only [cond, Bool.not]
    rw [app_uncons x]
    cases x.headD false with
    | false => exact means_map (ih _) (fun _ h => vis_101110 h) visH_101110
    | true =>
    generalize x.tail = x
    dsimp only [cond, Bool.not]
    rw [app_uncons x]
    cases x.headD false with
    | true => trivial
    | false =>
      have h1 := ih x.tail
      dsimp only [cond, Bool.not]
      cases e : visit n x.tail with
      | out => trivial
      | halt => rw [e] at h1; exact visH_1011110 h1
      | ret w => rw [e] at h1; exact visH_1011110' h1

/-! ## The round -/

/-- Read a word of 0s and 1s. -/
def bits (s : String) : List Bool := s.toList.map (· == '1')

/-- The 33 cells between the event cell and `y`, after the 0 next to it. -/
def HEAD : List Bool := bits "101010101010101010101101010010110"

/-- The middle of the round. -/
def cfgB (y : Tape) : Config := on y ([false], bits "01101001000101100010001000100010001011000101", .A)

/-- The start of the round. -/
def cfgA (y : Tape) : Config := on y (false :: HEAD, bits "011000101", .A)

/-- The six places at which the left side is visited: before the visit (D), or after it and the next step (C). -/
def place (q : St) (y : Tape) (r : List Bool) : Config := on y ([], false :: false :: r, q)

def rA1 := bits "1101101010110101010101010001000101001000101"
def rA2 := bits "1101100010110001010101010001010101001000101"
def rA3 := bits "1101001000101100010001000100010001011000101"
def rB1 := bits "11011000101100010001000100010001011000101"
def rB2 := bits "11011010101100010001010101010001011000101"
def rB3 := bits "11011000101101010101000101010101011000101"

theorem a0 (y : Tape) : steps 296 (cfgA y) = some (place .D y rA1) :=
  osteps_sound y 296 (by decide +kernel : osteps 296 (false :: HEAD, bits "011000101", .A) =
    some ([], false :: false :: rA1, .D))
theorem a1 (y : Tape) : steps 532 (place .C y rA1) = some (place .D y rA2) :=
  osteps_sound y 532 (by decide +kernel : osteps 532 ([], false :: false :: rA1, .C) =
    some ([], false :: false :: rA2, .D))
theorem a2 (y : Tape) : steps 424 (place .C y rA2) = some (place .D y rA3) :=
  osteps_sound y 424 (by decide +kernel : osteps 424 ([], false :: false :: rA2, .C) =
    some ([], false :: false :: rA3, .D))
theorem a3 (y : Tape) : steps 1 (place .C y rA3) = some (cfgB y) :=
  osteps_sound y 1 (by decide +kernel : osteps 1 ([], false :: false :: rA3, .C) =
    some ([false], bits "01101001000101100010001000100010001011000101", .A))
theorem b0 (y : Tape) : steps 19 (cfgB y) = some (place .D (cons true (cons false y)) rB1) :=
  osteps_sound y 19 (by decide +kernel :
    osteps 19 ([false], bits "01101001000101100010001000100010001011000101", .A) =
    some ([true, false], false :: false :: rB1, .D))
theorem b1 (y : Tape) : steps 428 (place .C y rB1) = some (place .D y rB2) :=
  osteps_sound y 428 (by decide +kernel : osteps 428 ([], false :: false :: rB1, .C) =
    some ([], false :: false :: rB2, .D))
theorem b2 (y : Tape) : steps 508 (place .C y rB2) = some (place .D y rB3) :=
  osteps_sound y 508 (by decide +kernel : osteps 508 ([], false :: false :: rB2, .C) =
    some ([], false :: false :: rB3, .D))
theorem b3 (y : Tape) : steps 192 (place .C y rB3) = some (cfgA y) :=
  osteps_sound y 192 (by decide +kernel : osteps 192 ([], false :: false :: rB3, .C) =
    some (false :: HEAD, bits "011000101", .A))

/-- **First half of a round: three visits.** -/
theorem half_A {y y1 y2 y3 : Tape} (h1 : Vis1 y y1) (h2 : Vis1 y1 y2) (h3 : Vis1 y2 y3) :
    ∃ t, steps t (cfgA y) = some (cfgB y3) := by
  obtain ⟨t1, e1⟩ := h1.run (app rA1 blank)
  obtain ⟨t2, e2⟩ := h2.run (app rA2 blank)
  obtain ⟨t3, e3⟩ := h3.run (app rA3 blank)
  exact ⟨_, steps_seq trans (a0 y) (steps_seq trans e1 (steps_seq trans (a1 y1) (steps_seq trans e2
    (steps_seq trans (a2 y2) (steps_seq trans e3 (a3 y3))))))⟩

/-- **Second half of a round: `10` in front, then three visits.** -/
theorem half_B {y y1 y2 y3 : Tape} (h1 : Vis1 (cons true (cons false y)) y1) (h2 : Vis1 y1 y2) (h3 : Vis1 y2 y3) :
    ∃ t, steps (t + 1) (cfgB y) = some (cfgA y3) := by
  obtain ⟨t1, e1⟩ := h1.run (app rB1 blank)
  obtain ⟨t2, e2⟩ := h2.run (app rB2 blank)
  obtain ⟨t3, e3⟩ := h3.run (app rB3 blank)
  have H := steps_seq trans (b0 y) (steps_seq trans e1 (steps_seq trans (b1 y1) (steps_seq trans e2
    (steps_seq trans (b2 y2) (steps_seq trans e3 (b3 y3))))))
  exact ⟨18 + (t1 + (428 + (t2 + (508 + (t3 + 192))))), steps_congr trans (by omega) H⟩

/-- `k` visits. -/
def visitN (n : Nat) : Nat → List Bool → Res
  | 0, w => .ret w
  | k + 1, w => (visit n w).bind (visitN n k)

/-- One round, from the middle of a round to the middle of the next: `10` in front, and six visits. -/
def next (n : Nat) (w : List Bool) : Res := visitN n 6 (true :: false :: w)

/-- What a round's result says about the run. -/
def Round (w : List Bool) : Res → Prop
  | .ret w' => ∃ t, steps (t + 1) (cfgB (app w blank)) = some (cfgB (app w' blank))
  | .halt => TM.Halts trans (cfgB (app w blank))
  | .out => True

/-- A visit in the round: either the run goes on behind it, or it halts, or nothing is said. -/
theorem visit_cases (n : Nat) (w : List Bool) {c : Config} {r : List Bool} {t : Nat}
    (hc : steps (t + 1) c = some (place .D (app w blank) r)) :
    (∃ w', visit n w = .ret w' ∧ ∃ t', steps (t' + 1) c = some (place .C (app w' blank) r)) ∨
    (visit n w = .halt ∧ TM.Halts trans c) ∨ visit n w = .out := by
  have h := visit_sound n w
  cases e : visit n w with
  | out => exact .inr (.inr rfl)
  | halt => rw [e] at h; exact .inr (.inl ⟨rfl, h.of_run hc⟩)
  | ret w' =>
    rw [e] at h
    obtain ⟨t', ht'⟩ := h.run (app r blank)
    exact .inl ⟨w', rfl, t + t', steps_congr trans (by omega) (steps_seq trans hc ht')⟩

theorem go_on {c d e : Config} {s : Nat} (h : ∃ t, steps (t + 1) c = some d) (h' : steps s d = some e) :
    ∃ t, steps (t + 1) c = some e := by
  obtain ⟨t, ht⟩ := h
  exact ⟨t + s, steps_congr trans (by omega) (steps_seq trans ht h')⟩

/-- **The law of one round.** -/
theorem round (n : Nat) (w : List Bool) : Round w (next n w) := by
  have c1 : ∃ t, steps (t + 1) (cfgB (app w blank)) = some (place .D (app (true :: false :: w) blank) rB1) :=
    ⟨18, b0 _⟩
  unfold next
  generalize true :: false :: w = x at c1 ⊢
  obtain ⟨t, ht⟩ := c1
  simp only [visitN]
  rcases visit_cases n x ht with ⟨x1, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
  · obtain ⟨t, ht⟩ := go_on h (b1 _)
    simp only [Res.bind]
    rcases visit_cases n x1 ht with ⟨x2, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
    · obtain ⟨t, ht⟩ := go_on h (b2 _)
      simp only
      rcases visit_cases n x2 ht with ⟨x3, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
      · obtain ⟨t, ht⟩ := go_on (go_on h (b3 _)) (a0 _)
        simp only
        rcases visit_cases n x3 ht with ⟨x4, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
        · obtain ⟨t, ht⟩ := go_on h (a1 _)
          simp only
          rcases visit_cases n x4 ht with ⟨x5, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
          · obtain ⟨t, ht⟩ := go_on h (a2 _)
            simp only
            rcases visit_cases n x5 ht with ⟨x6, e, h⟩ | ⟨e, h⟩ | e <;> rw [e]
            · exact go_on h (a3 _)
            · exact h
            · trivial
          · exact h
          · trivial
        · exact h
        · trivial
      · exact h
      · trivial
    · exact h
    · trivial
  · exact h
  · trivial

/-! ## The run from blank tape -/

/-- `y` when the run is first at `cfgA`. -/
def y0 : List Bool := bits "10001010100101"

/-- After 4,891 steps from blank tape the run is at the start of a round. -/
theorem start : steps 4891 init = some (cfgA (app y0 blank)) := by
  have h : fsteps 4891 (FCfg.blank .A) = some ⟨false :: HEAD ++ y0, bits "011000101", .A⟩ := by decide +kernel
  have := blank_reaches trans h
  simpa [cfgA, on, FCfg.toCfg, app_append'] using this

/-- The left side in the middle of the first round. -/
def z0 : List Bool := bits "10011010100101"

theorem y0_z0 : visitN 9 3 y0 = .ret z0 := by decide +kernel

theorem start_B : ∃ t, steps t init = some (cfgB (app z0 blank)) := by
  have v1 := visit_sound 9 y0
  have h := y0_z0
  simp only [visitN] at h
  cases e1 : visit 9 y0 with
  | halt => rw [e1] at h; cases h
  | out => rw [e1] at h; cases h
  | ret y1 =>
    rw [e1] at h v1
    simp only [Res.bind] at h
    have v2 := visit_sound 9 y1
    cases e2 : visit 9 y1 with
    | halt => rw [e2] at h; cases h
    | out => rw [e2] at h; cases h
    | ret y2 =>
      rw [e2] at h v2
      simp only at h
      have v3 := visit_sound 9 y2
      cases e3 : visit 9 y2 with
      | halt => rw [e3] at h; cases h
      | out => rw [e3] at h; cases h
      | ret y3 =>
        rw [e3] at h v3
        cases h
        obtain ⟨t, ht⟩ := half_A v1 v2 v3
        exact ⟨_, steps_seq trans start ht⟩

/-- The left side after `k` more rounds is `w`. -/
inductive Orbit : Nat → List Bool → Prop
  | zero : Orbit 0 z0
  | succ {k n : Nat} {w w' : List Bool} : Orbit k w → next n w = .ret w' → Orbit (k + 1) w'

theorem Orbit.reaches {k : Nat} {w : List Bool} (h : Orbit k w) :
    ∃ t, k ≤ t ∧ steps t init = some (cfgB (app w blank)) := by
  induction h with
  | zero => obtain ⟨t, ht⟩ := start_B; exact ⟨t, Nat.zero_le _, ht⟩
  | @succ k n w w' _ e ih =>
    obtain ⟨t, hk, ht⟩ := ih
    have r := round n w
    rw [e] at r
    obtain ⟨s, hs⟩ := r
    exact ⟨t + (s + 1), by omega, steps_seq trans ht hs⟩

/-- **If the rounds go on for ever, this machine never halts from blank tape.** -/
theorem not_halts_of_orbit (H : ∀ k, ∃ w, Orbit k w) : ¬ H55410.HaltsFromBlank := by
  rw [halts_iff_mirror_A]
  refine not_halts_of_forall trans fun n => ?_
  obtain ⟨w, hw⟩ := H n
  obtain ⟨t, hk, ht⟩ := hw.reaches
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact steps_le trans ht

/-- **If a round comes to a halt, this machine halts from blank tape.** -/
theorem halts_of_orbit {k n : Nat} {w : List Bool} (h : Orbit k w) (e : next n w = .halt) :
    H55410.HaltsFromBlank := by
  rw [halts_iff_mirror_A]
  obtain ⟨t, _, ht⟩ := h.reaches
  have r := round n w
  rw [e] at r
  exact halts_of_run ht r

end H55410M
