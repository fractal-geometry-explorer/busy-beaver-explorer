import RoundRules

/-! The rounds of 1RB1RF_1RC0RA_1LD1RE_1LE0LE_0RA0LD_0RB--- as letters that pass through the cells, and the program
that follows them as a list of counts.

A letter stands for one visit of the head with a few cells in front of the word: `R` is `x ↦ e(1x)`, a whole round.
`go` sends such a visit through the cells of a zone and returns what the zone becomes, the letters handed on to the
rest of the tape, and the machine steps made inside.  So `n` rounds on a tape are a list of letters on the first
cells, then another list on the next cells, and so on until no letter is left.  A list is kept as blocks: `h` letters
`e`, then one other letter; the last block, always an `R`, is kept with its number of copies (`Stream`).

`run_sound`: if the program comes to the end of the list with the count `C`, the machine makes at least `C` steps. -/

namespace H75094

open TM

/-! ### Visits with their steps -/

/-- The visit to `x` leaves `y` and takes at least `c` steps. -/
def Vis (c : Nat) (x y : Tape) : Prop :=
  ∀ L : Tape, ∃ n, c ≤ n ∧ steps n ⟨cons false L, x, .A⟩ = some ⟨L, cons false y, .D⟩

theorem Vis.mono {c c' : Nat} {x y : Tape} (h : Vis c x y) (hc : c' ≤ c) : Vis c' x y := fun L => by
  obtain ⟨n, hn, hs⟩ := h L
  exact ⟨n, Nat.le_trans hc hn, hs⟩

theorem v000 (x : Tape) : Vis 5 (app [false, false, false] x) (app [false, false, true] x) := fun _ => ⟨5, Nat.le_refl _, rfl⟩
theorem v0011 (x : Tape) : Vis 13 (app [false, false, true, true] x) (app [false, false, true, false] x) :=
  fun _ => ⟨13, Nat.le_refl _, rfl⟩
theorem v10011 (x : Tape) : Vis 9 (app [true, false, false, true, true] x) (app [false, true, false, false, false] x) :=
  fun _ => ⟨9, Nat.le_refl _, rfl⟩

/-- Two runs with a run between them. -/
theorem glue {a n b : Nat} {c₁ c₂ c₃ c₄ : Config} (h₁ : steps a c₁ = some c₂) (h₂ : steps n c₂ = some c₃)
    (h₃ : steps b c₃ = some c₄) : steps (a + n + b) c₁ = some c₄ :=
  steps_seq _ (steps_seq _ h₁ h₂) h₃

theorem v01 {c : Nat} {x y : Tape} (h : Vis c x y) : Vis (4 + c) (app [false, true] x) (app [false, true] y) := fun L => by
  obtain ⟨n, hn, hs⟩ := h (app [true, false] L)
  exact ⟨2 + n + 2, by omega, glue (c₂ := ⟨cons false (app [true, false] L), x, .A⟩) rfl hs (back_01 L y)⟩

theorem v0010 {c : Nat} {x y : Tape} (h : Vis c x y) :
    Vis (8 + c) (app [false, false, true, false] x) (app [false, false, false, true] y) := fun L => by
  obtain ⟨n, hn, hs⟩ := h (app [true, true, true, false] L)
  exact ⟨4 + n + 4, by omega, glue (c₂ := ⟨cons false (app [true, true, true, false] L), x, .A⟩) rfl hs rfl⟩

theorem v1000 {c : Nat} {x y : Tape} (h : Vis c x y) :
    Vis (12 + c) (app [true, false, false, false] x) (app [false, true, false, true] y) := fun L => by
  obtain ⟨n, hn, hs⟩ := h (app [true, false, true, false] L)
  exact ⟨8 + n + 4, by omega, glue (c₂ := ⟨cons false (app [true, false, true, false] L), x, .A⟩) rfl hs rfl⟩

theorem v101 {c d : Nat} {x y z : Tape} (h₁ : Vis c x y) (h₂ : Vis d (cons true y) z) :
    Vis (7 + c + d) (app [true, false, true] x) (app [false, true] z) := fun L => by
  obtain ⟨n, hn, hs⟩ := h₁ (app [false, true, false] L)
  obtain ⟨m, hm, ht⟩ := h₂ (app [true, false] L)
  exact ⟨3 + n + 2 + m + 2, by omega, steps_seq _ (steps_seq _
    (glue (c₂ := ⟨cons false (app [false, true, false] L), x, .A⟩) (c₄ := ⟨cons false (app [true, false] L), cons true y, .A⟩)
      rfl hs rfl) ht) (back_01 L z)⟩

theorem v10010 {c d : Nat} {x y z : Tape} (h₁ : Vis c x y) (h₂ : Vis d (app [false, false, true] y) z) :
    Vis (11 + c + d) (app [true, false, false, true, false] x) (app [false, true] z) := fun L => by
  obtain ⟨n, hn, hs⟩ := h₁ (app [true, true, false, true, false] L)
  obtain ⟨m, hm, ht⟩ := h₂ (app [true, false] L)
  exact ⟨5 + n + 4 + m + 2, by omega, steps_seq _ (steps_seq _
    (glue (c₂ := ⟨cons false (app [true, true, false, true, false] L), x, .A⟩)
      (c₄ := ⟨cons false (app [true, false] L), app [false, false, true] y, .A⟩) rfl hs rfl) ht) (back_01 L z)⟩

/-! ### Letters -/

/-- The letters, named by the cells in front of the word: `e` none, `F` 0, `G` 00, `D` 001, `R` 1, `P` 10, `Q` 100, `W` 1001. -/
inductive Lt where
  | e | F | G | D | R | P | Q | W
  deriving DecidableEq, Repr

def pre : Lt → List Bool
  | .e => [] | .F => [false] | .G => [false, false] | .D => [false, false, true]
  | .R => [true] | .P => [true, false] | .Q => [true, false, false] | .W => [true, false, false, true]

/-- The letters `ls`, one visit after the other, turn `x` into `y` in at least `c` steps. -/
def Sq : Nat → List Lt → Tape → Tape → Prop
  | c, [], x, y => c = 0 ∧ x = y
  | c, l :: ls, x, y => ∃ c₁ c₂ z, c ≤ c₁ + c₂ ∧ Vis c₁ (app (pre l) x) z ∧ Sq c₂ ls z y

theorem Sq.append {ls : List Lt} : ∀ {c c' : Nat} {ms : List Lt} {x y z : Tape}, Sq c ls x y → Sq c' ms y z →
    ∃ d, c + c' ≤ d ∧ Sq d (ls ++ ms) x z := by
  induction ls with
  | nil => rintro c c' ms x y z ⟨rfl, rfl⟩ h; exact ⟨c', by omega, h⟩
  | cons l ls ih =>
    rintro c c' ms x y z ⟨c₁, c₂, w, hc, hv, hs⟩ h
    obtain ⟨d, hd, hr⟩ := ih hs h
    exact ⟨c₁ + d, by omega, c₁, d, w, Nat.le_refl _, hv, hr⟩

theorem Sq.split {ls : List Lt} : ∀ {c : Nat} {ms : List Lt} {x z : Tape}, Sq c (ls ++ ms) x z →
    ∃ c₁ c₂ y, c ≤ c₁ + c₂ ∧ Sq c₁ ls x y ∧ Sq c₂ ms y z := by
  induction ls with
  | nil => intro c ms x z h; exact ⟨0, c, x, by omega, ⟨rfl, rfl⟩, h⟩
  | cons l ls ih =>
    rintro c ms x z ⟨c₁, c₂, w, hc, hv, hs⟩
    obtain ⟨d₁, d₂, y, hd, h₁, h₂⟩ := ih hs
    exact ⟨c₁ + d₁, d₂, y, by omega, ⟨c₁, d₁, w, Nat.le_refl _, hv, h₁⟩, h₂⟩

/-- The letters `ls` turn the zone `w` into `w'` in `c` steps of their own and hand on the letters `os`. -/
def Zone (c : Nat) (w : List Bool) (ls : List Lt) (w' : List Bool) (os : List Lt) : Prop :=
  ∀ (c' : Nat) (x y : Tape), Sq c' os x y → ∃ d, c + c' ≤ d ∧ Sq d ls (app w x) (app w' y)

theorem Zone.nil (w : List Bool) : Zone 0 w [] w [] := by
  rintro c' x y ⟨rfl, rfl⟩; exact ⟨0, by omega, rfl, rfl⟩

theorem Zone.comp {c d : Nat} {w w₁ w₂ : List Bool} {l₁ l₂ o₁ o₂ : List Lt} (h₁ : Zone c w l₁ w₁ o₁)
    (h₂ : Zone d w₁ l₂ w₂ o₂) : Zone (c + d) w (l₁ ++ l₂) w₂ (o₁ ++ o₂) := by
  intro c' x y h
  obtain ⟨a, b, z, hc, ha, hb⟩ := h.split
  obtain ⟨p, hp, h₁⟩ := h₁ a x z ha
  obtain ⟨q, hq, h₂⟩ := h₂ b z y hb
  obtain ⟨r, hr, hs⟩ := h₁.append h₂
  exact ⟨r, by omega, hs⟩

/-- One visit to the word `q x`, where `q` is known: the new cells, the letters handed on to `x`, the steps made. -/
def go : Nat → List Bool → Option (List Bool × List Lt × Nat)
  | 0, _ => none
  | n + 1, q =>
    match q with
    | false :: false :: false :: r => some (false :: false :: true :: r, [], 5)
    | false :: false :: true :: true :: r => some (false :: false :: true :: false :: r, [], 13)
    | false :: false :: true :: false :: r =>
      match go n r with
      | some (r', o, c) => some (false :: false :: false :: true :: r', o, 8 + c)
      | none => none
    | false :: true :: r =>
      match go n r with
      | some (r', o, c) => some (false :: true :: r', o, 4 + c)
      | none => none
    | true :: false :: true :: r =>
      match go n r with
      | some (r₁, o₁, c₁) =>
        match go n (true :: r₁) with
        | some (r₂, o₂, c₂) => some (false :: true :: r₂, o₁ ++ o₂, 7 + c₁ + c₂)
        | none => none
      | none => none
    | true :: false :: false :: false :: r =>
      match go n r with
      | some (r', o, c) => some (false :: true :: false :: true :: r', o, 12 + c)
      | none => none
    | true :: false :: false :: true :: true :: r => some (false :: true :: false :: false :: false :: r, [], 9)
    | true :: false :: false :: true :: false :: r =>
      match go n r with
      | some (r₁, o₁, c₁) =>
        match go n (false :: false :: true :: r₁) with
        | some (r₂, o₂, c₂) => some (false :: true :: r₂, o₁ ++ o₂, 11 + c₁ + c₂)
        | none => none
      | none => none
    | [] => some ([], [.e], 0)
    | [false] => some ([], [.F], 0)
    | [false, false] => some ([], [.G], 0)
    | [false, false, true] => some ([], [.D], 0)
    | [true] => some ([], [.R], 0)
    | [true, false] => some ([], [.P], 0)
    | [true, false, false] => some ([], [.Q], 0)
    | [true, false, false, true] => some ([], [.W], 0)
    | true :: true :: _ => none

theorem go_sound (n : Nat) : ∀ {q w' : List Bool} {os : List Lt} {c : Nat}, go n q = some (w', os, c) →
    ∀ (c' : Nat) (x y : Tape), Sq c' os x y → Vis (c + c') (app q x) (app w' y) := by
  have one : ∀ (l : Lt) (c' : Nat) (x y : Tape), Sq c' [l] x y → Vis (0 + c') (app (pre l) x) y := by
    rintro l c' x y ⟨a, b, z, hc, hv, rfl, rfl⟩; exact hv.mono (by omega)
  induction n with
  | zero => intro q w' os c h; simp [go] at h
  | succ n ih =>
    intro q w' os c h c' x y hs
    unfold go at h
    split at h
    · cases h; obtain ⟨rfl, rfl⟩ := hs; exact v000 _
    · cases h; obtain ⟨rfl, rfl⟩ := hs; exact v0011 _
    · split at h
      rotate_left
      · cases h
      rename_i e; cases h; exact (v0010 (ih e _ _ _ hs)).mono (by omega)
    · split at h
      rotate_left
      · cases h
      rename_i e; cases h; exact (v01 (ih e _ _ _ hs)).mono (by omega)
    · split at h
      rotate_left
      · cases h
      rename_i e
      split at h
      rotate_left
      · cases h
      rename_i e'; cases h
      obtain ⟨a, b, z, hc, ha, hb⟩ := hs.split
      exact (v101 (ih e _ _ _ ha) (ih e' _ _ _ hb)).mono (by omega)
    · split at h
      rotate_left
      · cases h
      rename_i e; cases h; exact (v1000 (ih e _ _ _ hs)).mono (by omega)
    · cases h; obtain ⟨rfl, rfl⟩ := hs; exact v10011 _
    · split at h
      rotate_left
      · cases h
      rename_i e
      split at h
      rotate_left
      · cases h
      rename_i e'; cases h
      obtain ⟨a, b, z, hc, ha, hb⟩ := hs.split
      exact (v10010 (ih e _ _ _ ha) (ih e' _ _ _ hb)).mono (by omega)
    · cases h; exact one .e _ _ _ hs
    · cases h; exact one .F _ _ _ hs
    · cases h; exact one .G _ _ _ hs
    · cases h; exact one .D _ _ _ hs
    · cases h; exact one .R _ _ _ hs
    · cases h; exact one .P _ _ _ hs
    · cases h; exact one .Q _ _ _ hs
    · cases h; exact one .W _ _ _ hs
    · cases h

/-- One letter into the zone `w`. -/
theorem go_zone {n : Nat} {l : Lt} {w w' : List Bool} {os : List Lt} {c : Nat} (h : go n (pre l ++ w) = some (w', os, c)) :
    Zone c w [l] w' os := by
  intro c' x y hs
  have := go_sound n h c' x y hs
  rw [← app_app] at this
  exact ⟨c + c', Nat.le_refl _, c + c', 0, _, Nat.le_refl _, this, rfl, rfl⟩

/-- A zone behind a zone. -/
theorem Zone.stack {c d : Nat} {w w' v v' : List Bool} {ls ms os : List Lt} (h₁ : Zone c w ls w' ms)
    (h₂ : Zone d v ms v' os) : Zone (c + d) (w ++ v) ls (w' ++ v') os := by
  intro c' x y h
  obtain ⟨p, hp, h₂⟩ := h₂ c' x y h
  obtain ⟨q, hq, h₁⟩ := h₁ p _ _ h₂
  rw [app_app, app_app] at h₁
  exact ⟨q, by omega, h₁⟩

theorem Zone.mono {c c' : Nat} {w w' : List Bool} {ls os : List Lt} (h : Zone c w ls w' os) (hc : c' ≤ c) :
    Zone c' w ls w' os := fun a x y hs => by
  obtain ⟨d, hd, h⟩ := h a x y hs
  exact ⟨d, by omega, h⟩

/-! ### Many letters `e` at once -/

/-- `h` letters `e`. -/
abbrev es (h : Nat) : List Lt := List.replicate h .e

theorem es_add (a b : Nat) : es (a + b) = es a ++ es b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add]; show Lt.e :: es (a + b) = Lt.e :: (es a ++ es b); rw [ih]

/-- The digit cells: `a`, `b`, `c` for 0, 1, 2. -/
def dg : Nat → List Bool
  | 0 => [false, false, false, true]
  | 1 => [false, false, true, true]
  | _ => [false, false, true, false]

/-- `h` letters `e` at a digit: the digit counts them in base 3 and hands on the carries. -/
theorem dg_es (h : Nat) : ∀ d, d < 3 → Zone (4 * h) (dg d) (es h) (dg ((d + h) % 3)) (es ((d + h) / 3)) := by
  induction h with
  | zero =>
    intro d hd
    have e1 : (d + 0) % 3 = d := by omega
    have e2 : (d + 0) / 3 = 0 := by omega
    rw [e1, e2]; exact Zone.nil _
  | succ h ih =>
    intro d hd
    match d, hd with
    | 0, _ =>
      have a : Zone 5 (dg 0) [.e] (dg 1) [] := go_zone (n := 9) rfl
      have := (a.comp (ih 1 (by omega))).mono (c' := 4 * (h + 1)) (by omega)
      rw [show 0 + (h + 1) = 1 + h by omega]; exact this
    | 1, _ =>
      have a : Zone 13 (dg 1) [.e] (dg 2) [] := go_zone (n := 9) rfl
      have := (a.comp (ih 2 (by omega))).mono (c' := 4 * (h + 1)) (by omega)
      rw [show 1 + (h + 1) = 2 + h by omega]; exact this
    | 2, _ =>
      have a : Zone 8 (dg 2) [.e] (dg 0) [.e] := go_zone (n := 9) rfl
      have := (a.comp (ih 0 (by omega))).mono (c' := 4 * (h + 1)) (by omega)
      rw [show (2 + (h + 1)) % 3 = (0 + h) % 3 by omega, show (2 + (h + 1)) / 3 = (0 + h) / 3 + 1 by omega]; exact this

/-- `h` letters `e` at a pair: all of them pass. -/
theorem pair_es (h : Nat) : Zone (4 * h) [false, true] (es h) [false, true] (es h) := by
  induction h with
  | zero => exact Zone.nil _
  | succ h ih =>
    have a : Zone 4 [false, true] [.e] [false, true] [.e] := go_zone (n := 9) rfl
    exact (a.comp ih).mono (by omega)

/-- `h` letters `e` into a zone that is made of pairs and digits. -/
def many : List Bool → Nat → Option (List Bool × Nat × Nat)
  | [], h => some ([], h, 0)
  | false :: true :: r, h =>
    match many r h with
    | some (r', k, c) => some (false :: true :: r', k, 4 * h + c)
    | none => none
  | false :: false :: false :: true :: r, h =>
    match many r (h / 3) with
    | some (r', k, c) => some (dg (h % 3) ++ r', k, 4 * h + c)
    | none => none
  | false :: false :: true :: true :: r, h =>
    match many r ((1 + h) / 3) with
    | some (r', k, c) => some (dg ((1 + h) % 3) ++ r', k, 4 * h + c)
    | none => none
  | false :: false :: true :: false :: r, h =>
    match many r ((2 + h) / 3) with
    | some (r', k, c) => some (dg ((2 + h) % 3) ++ r', k, 4 * h + c)
    | none => none
  | _, _ => none

theorem many_zone (w : List Bool) (h : Nat) : ∀ {w' k c}, many w h = some (w', k, c) → Zone c w (es h) w' (es k) := by
  fun_induction many w h with
  | case1 h => intro w' k c e; cases e; intro c' x y hs; exact ⟨c', by omega, hs⟩
  | case2 r h r' k c e ih => intro w' k' c' e'; cases e'; exact (pair_es h).stack (ih e)
  | case4 r h r' k c e ih =>
    intro w' k' c' e'; cases e'
    have := dg_es h 0 (by omega); rw [Nat.zero_add] at this; exact this.stack (ih e)
  | case6 r h r' k c e ih => intro w' k' c' e'; cases e'; exact (dg_es h 1 (by omega)).stack (ih e)
  | case8 r h r' k c e ih => intro w' k' c' e'; cases e'; exact (dg_es h 2 (by omega)).stack (ih e)
  | _ => intro w' k c e; simp_all

/-! ### Blocks and streams -/

/-- A block: `h` letters `e`, then the letter `l`. -/
abbrev Bk := Nat × Lt

/-- The letters of a list of blocks, first block first. -/
def den : List Bk → List Lt
  | [] => []
  | (h, l) :: r => es h ++ l :: den r

theorem den_append (a b : List Bk) : den (a ++ b) = den a ++ den b := by
  induction a with
  | nil => rfl
  | cons p a ih => obtain ⟨h, l⟩ := p; simp [den, ih]

/-- What a zone looks like while letters are sent in: its cells, the blocks handed on (last one first), the letters
`e` handed on since, the steps made. -/
structure Zs where
  w : List Bool
  acc : List Bk
  t : Nat
  c : Nat

def Zs.out (z : Zs) : List Lt := den z.acc.reverse ++ es z.t

/-- Hand on some letters. -/
def emit : List Lt → List Bk → Nat → List Bk × Nat
  | [], a, t => (a, t)
  | .e :: ls, a, t => emit ls a (t + 1)
  | l :: ls, a, t => emit ls ((t, l) :: a) 0

theorem emit_out (ls : List Lt) : ∀ (a : List Bk) (t : Nat),
    den (emit ls a t).1.reverse ++ es (emit ls a t).2 = den a.reverse ++ es t ++ ls := by
  induction ls with
  | nil => intro a t; simp [emit]
  | cons l ls ih =>
    intro a t
    by_cases hl : l = .e
    · subst hl
      show den (emit ls a (t + 1)).1.reverse ++ es (emit ls a (t + 1)).2 = _
      rw [ih, es_add]; simp
    · have : emit (l :: ls) a t = emit ls ((t, l) :: a) 0 := by cases l <;> first | rfl | exact absurd rfl hl
      rw [this, ih]; simp [den_append, den]

/-- One letter. -/
def Zs.put (l : Lt) (z : Zs) : Option Zs :=
  match go 64 (pre l ++ z.w) with
  | some (w', os, c) =>
    match emit os z.acc z.t with
    | (a, t) => some ⟨w', a, t, z.c + c⟩
  | none => none

/-- `h` letters `e`; the first argument is fuel. -/
def Zs.hits : Nat → Nat → Zs → Option Zs
  | _, 0, z => some z
  | 0, _ + 1, _ => none
  | n + 1, h + 1, z =>
    match many z.w (h + 1) with
    | some (w', k, c) => some ⟨w', z.acc, z.t + k, z.c + c⟩
    | none =>
      match z.put .e with
      | some z' => Zs.hits n h z'
      | none => none

/-- One block. -/
def Zs.block (h : Nat) (l : Lt) (z : Zs) : Option Zs :=
  match z.hits 64 h with
  | some z' => z'.put l
  | none => none

/-- All blocks of a list. -/
def Zs.blocks : List Bk → Zs → Option Zs
  | [], z => some z
  | (h, l) :: r, z =>
    match z.block h l with
    | some z' => Zs.blocks r z'
    | none => none

/-- `z'` comes from `z` by the letters `ls`. -/
def Zs.By (ls : List Lt) (z z' : Zs) : Prop :=
  ∃ c os, z'.c = z.c + c ∧ z'.out = z.out ++ os ∧ Zone c z.w ls z'.w os

theorem Zs.By.refl (z : Zs) : Zs.By [] z z := ⟨0, [], by simp, by simp, Zone.nil _⟩

theorem Zs.By.trans {l₁ l₂ : List Lt} {a b c : Zs} (h₁ : Zs.By l₁ a b) (h₂ : Zs.By l₂ b c) : Zs.By (l₁ ++ l₂) a c := by
  obtain ⟨p, o, hc, ho, hz⟩ := h₁
  obtain ⟨q, o', hc', ho', hz'⟩ := h₂
  exact ⟨p + q, o ++ o', by omega, by rw [ho', ho, List.append_assoc], hz.comp hz'⟩

theorem Zs.put_by {l : Lt} {z z' : Zs} (h : z.put l = some z') : Zs.By [l] z z' := by
  unfold Zs.put at h
  split at h
  rotate_left
  · cases h
  rename_i w' os c e
  cases h
  exact ⟨c, os, rfl, emit_out os z.acc z.t, go_zone e⟩

theorem Zs.hits_by (n : Nat) : ∀ {h : Nat} {z z' : Zs}, z.hits n h = some z' → Zs.By (es h) z z' := by
  induction n with
  | zero => intro h z z' e; cases h <;> simp [Zs.hits] at e; subst e; exact .refl _
  | succ n ih =>
    intro h z z' e
    cases h with
    | zero => simp [Zs.hits] at e; subst e; exact .refl _
    | succ h =>
      unfold Zs.hits at e
      split at e
      · rename_i w' k c hm
        cases e
        exact ⟨c, es k, rfl, by simp only [Zs.out, es_add, List.append_assoc], many_zone _ _ hm⟩
      · split at e
        rotate_left
        · cases e
        rename_i z₁ hp
        exact (Zs.put_by hp).trans (ih e)

theorem Zs.block_by {h : Nat} {l : Lt} {z z' : Zs} (e : z.block h l = some z') : Zs.By (es h ++ [l]) z z' := by
  unfold Zs.block at e
  split at e
  rotate_left
  · cases e
  rename_i z₁ hh
  exact (Zs.hits_by _ hh).trans (Zs.put_by e)

theorem Zs.blocks_by (bs : List Bk) : ∀ {z z' : Zs}, z.blocks bs = some z' → Zs.By (den bs) z z' := by
  induction bs with
  | nil => intro z z' e; cases e; exact .refl _
  | cons b bs ih =>
    obtain ⟨h, l⟩ := b
    intro z z' e
    unfold Zs.blocks at e
    split at e
    rotate_left
    · cases e
    rename_i z₁ hb
    have := (Zs.block_by hb).trans (ih e)
    simpa [den] using this

/-- `m` copies of the block `(h, R)`. -/
def tl (h : Nat) : Nat → List Lt
  | 0 => []
  | m + 1 => (es h ++ [.R]) ++ tl h m

/-- A stream of letters: the blocks `bs`, then `m` copies of `(h, R)`, then `t` letters `e`. -/
structure Stream where
  bs : List Bk
  h : Nat
  m : Nat
  t : Nat

def Stream.den (s : Stream) : List Lt := H75094.den s.bs ++ (tl s.h s.m ++ es s.t)

/-- The copies at the end: if one copy leaves the zone as it is and hands on one block, all copies do. -/
def Zs.copies (h : Nat) : Nat → Nat → Zs → Option (Zs × Nat × Nat)
  | _, 0, z => some (z, 0, 0)
  | 0, _ + 1, _ => none
  | n + 1, m + 1, z =>
    match Zs.block h .R ⟨z.w, [], 0, 0⟩ with
    | some ⟨w', [(k, .R)], 0, c⟩ =>
      if w' = z.w ∧ z.t = 0 then some (⟨z.w, z.acc, 0, z.c + (m + 1) * c⟩, k, m + 1) else
        match z.block h .R with
        | some z' => Zs.copies h n m z'
        | none => none
    | _ =>
      match z.block h .R with
      | some z' => Zs.copies h n m z'
      | none => none

theorem copies_zone {c h k : Nat} {w : List Bool} (hz : Zone c w (es h ++ [.R]) w (es k ++ [.R])) (m : Nat) :
    Zone (m * c) w (tl h m) w (tl k m) := by
  induction m with
  | zero => rw [Nat.zero_mul]; exact Zone.nil _
  | succ m ih => exact (hz.comp ih).mono (by rw [Nat.succ_mul]; omega)

/-- `z'` and `m'` copies of `(k, R)` come from `z` by the letters `ls`. -/
def Zs.By' (ls : List Lt) (z : Zs) (r : Zs × Nat × Nat) : Prop :=
  ∃ c os, r.1.c = z.c + c ∧ r.1.out ++ tl r.2.1 r.2.2 = z.out ++ os ∧ Zone c z.w ls r.1.w os

theorem Zs.copies_by (h n : Nat) : ∀ {m : Nat} {z : Zs} {r : Zs × Nat × Nat}, z.copies h n m = some r →
    Zs.By' (tl h m) z r := by
  have cons : ∀ {m : Nat} {z z₁ : Zs} {r : Zs × Nat × Nat}, z.block h .R = some z₁ → Zs.By' (tl h m) z₁ r →
      Zs.By' (tl h (m + 1)) z r := by
    rintro m z z₁ r hb ⟨c, os, h₁, h₂, h₃⟩
    obtain ⟨c', os', g₁, g₂, g₃⟩ := Zs.block_by hb
    exact ⟨c' + c, os' ++ os, by omega, by rw [h₂, g₂, List.append_assoc], g₃.comp h₃⟩
  induction n with
  | zero =>
    intro m z r e
    cases m <;> simp [Zs.copies] at e
    subst e; exact ⟨0, [], by simp, by simp [tl], Zone.nil _⟩
  | succ n ih =>
    intro m z r e
    cases m with
    | zero => simp [Zs.copies] at e; subst e; exact ⟨0, [], by simp, by simp [tl], Zone.nil _⟩
    | succ m =>
      unfold Zs.copies at e
      split at e
      · rename_i w' k c hb
        split at e
        · rename_i hw
          cases e
          obtain ⟨c', os, h₁, h₂, h₃⟩ := Zs.block_by hb
          simp [Zs.out, H75094.den] at h₁ h₂
          subst h₁; rw [← h₂, hw.1] at h₃
          exact ⟨(m + 1) * c, tl k (m + 1), rfl, by simp [Zs.out, hw.2], copies_zone h₃ _⟩
        · split at e
          rotate_left
          · cases e
          rename_i z₁ hz; exact cons hz (ih e)
      · split at e
        rotate_left
        · cases e
        rename_i z₁ hz; exact cons hz (ih e)

/-- The stream through the zone `w`: what is handed on, and the steps made. -/
def Stream.pass (w : List Bool) (s : Stream) : Option (Stream × Nat) :=
  match Zs.blocks s.bs ⟨w, [], 0, 0⟩ with
  | none => none
  | some z =>
    match z.copies s.h 64 s.m with
    | none => none
    | some (z', k, 0) =>
      match z'.hits 64 s.t with
      | none => none
      | some z'' => some (⟨z''.acc.reverse, k, 0, z''.t⟩, z''.c)
    | some (z', k, m + 1) =>
      if s.t = 0 ∧ z'.t = 0 then some (⟨z'.acc.reverse, k, m + 1, 0⟩, z'.c) else none

theorem Stream.pass_zone {w : List Bool} {s s' : Stream} {c : Nat} (e : s.pass w = some (s', c)) :
    ∃ w', Zone c w s.den w' s'.den := by
  unfold Stream.pass at e
  split at e
  · cases e
  rename_i z hb
  obtain ⟨c₁, o₁, a₁, b₁, z₁⟩ := Zs.blocks_by _ hb
  simp [Zs.out, H75094.den] at a₁ b₁
  split at e
  · cases e
  · rename_i z' k hc
    split at e
    · cases e
    rename_i z'' hh
    obtain ⟨c₂, o₂, a₂, b₂, z₂⟩ := Zs.copies_by _ _ hc
    obtain ⟨c₃, o₃, a₃, b₃, z₃⟩ := Zs.hits_by _ hh
    cases e
    refine ⟨z''.w, ?_⟩
    have := z₁.comp (z₂.comp z₃)
    have eo : (⟨z''.acc.reverse, k, 0, z''.t⟩ : Stream).den = o₁ ++ (o₂ ++ o₃) := by
      simp only [tl, List.append_nil] at b₂
      show H75094.den _ ++ ([] ++ es _) = _
      rw [List.nil_append, ← List.append_assoc, ← b₁]
      show z''.out = z.out ++ o₂ ++ o₃
      rw [b₃, b₂]
    rw [eo, show z''.c = c₁ + (c₂ + c₃) by simp_all; omega]
    exact this
  · rename_i z' k m hc
    split at e
    rotate_left
    · cases e
    rename_i ht
    obtain ⟨c₂, o₂, a₂, b₂, z₂⟩ := Zs.copies_by _ _ hc
    cases e
    refine ⟨z'.w, ?_⟩
    have := z₁.comp z₂
    have eo : (⟨z'.acc.reverse, k, m + 1, 0⟩ : Stream).den = o₁ ++ o₂ := by
      show H75094.den _ ++ (tl k (m + 1) ++ es 0) = _
      rw [← b₁]
      have b₂' : z'.out ++ tl k (m + 1) = z.out ++ o₂ := b₂
      show _ = z.out ++ o₂
      rw [← b₂']; simp [Zs.out, ht.2]
    have es : s.den = H75094.den s.bs ++ tl s.h s.m := by simp [Stream.den, ht.1]
    rw [eo, es, show z'.c = c₁ + c₂ by simp_all]
    exact this

/-! ### The whole run -/

/-- How many blank cells the next zone gets. -/
def cells : Stream → Nat
  | ⟨(0, l) :: _, _, _, _⟩ => match l with | .R => 3 | .D => 1 | .F => 2 | .W => 1 | .Q => 1 | .P => 2 | .G => 1 | .e => 4
  | ⟨[], 0, _ + 1, _⟩ => 3
  | _ => 4

def blanks : Nat → List Bool
  | 0 => []
  | n + 1 => false :: blanks n

theorem app_blanks (n : Nat) : app (blanks n) blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (app (blanks n) blank) = blank; rw [ih, cons_false_blank]

def Stream.done : Stream → Bool
  | ⟨[], _, 0, 0⟩ => true
  | _ => false

theorem Stream.done_den {s : Stream} (h : s.done = true) : s.den = [] := by
  unfold Stream.done at h
  split at h
  · rfl
  · cases h

/-- Send the stream through zone after zone until nothing is left of it; the steps made in all. -/
def loop : Nat → Stream → Nat → Option Nat
  | 0, _, _ => none
  | n + 1, s, C =>
    match s.done with
    | true => some C
    | false =>
      match s.pass (blanks (cells s)) with
      | some (s', c) => loop n s' (C + c)
      | none => none

theorem loop_sound (n : Nat) : ∀ {s : Stream} {C T : Nat}, loop n s C = some T →
    ∃ d y, T ≤ C + d ∧ Sq d s.den blank y := by
  induction n with
  | zero => intro s C T h; cases h
  | succ n ih =>
    intro s C T h
    unfold loop at h
    split at h
    · rename_i hd; cases h
      exact ⟨0, blank, by omega, by rw [Stream.done_den hd]; exact ⟨rfl, rfl⟩⟩
    · split at h
      rotate_left
      · cases h
      rename_i s' c hp
      obtain ⟨d, y, hd, hs⟩ := ih h
      obtain ⟨w', hz⟩ := Stream.pass_zone hp
      obtain ⟨d', hd', hs'⟩ := hz d blank y hs
      rw [app_blanks] at hs'
      exact ⟨d', app w' y, by omega, hs'⟩

/-- `m` rounds from the word `w`, followed by at most `n` zones: a number of steps the machine makes. -/
def run (n : Nat) (w : List Bool) (m : Nat) : Option Nat :=
  match Stream.pass w ⟨[], 0, m, 0⟩ with
  | some (s, c) => loop n s c
  | none => none

theorem rounds (m : Nat) : ∀ {c : Nat} {x y : Tape}, Sq c (tl 0 m) x y → ∃ n, c ≤ n ∧ steps n (Start x) = some (Start y) := by
  induction m with
  | zero => rintro c x y ⟨rfl, rfl⟩; exact ⟨0, Nat.le_refl _, rfl⟩
  | succ m ih =>
    rintro c x y ⟨c₁, c₂, z, hc, hv, hs⟩
    obtain ⟨n, hn, h⟩ := hv blank
    obtain ⟨k, hk, h'⟩ := ih hs
    have h1 : steps 2 (Start x) = some ⟨cons false blank, cons true x, .A⟩ := rfl
    exact ⟨2 + n + k, by omega, steps_seq _ (steps_seq _ h1 h) h'⟩

/-- If the program ends with the count `T`, the machine makes at least `T` steps from the word `w`. -/
theorem run_sound {n m T : Nat} {w : List Bool} (h : run n w m = some T) : ∃ c, steps T (Start (app w blank)) = some c := by
  unfold run at h
  split at h
  rotate_left
  · cases h
  rename_i s c hp
  obtain ⟨d, y, hd, hs⟩ := loop_sound n h
  obtain ⟨w', hz⟩ := Stream.pass_zone hp
  obtain ⟨d', hd', hs'⟩ := hz d blank y hs
  have e : (⟨[], 0, m, 0⟩ : Stream).den = tl 0 m := by simp [Stream.den, H75094.den]
  rw [e] at hs'
  obtain ⟨k, hk, hr⟩ := rounds m hs'
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show T ≤ k by omega)
  exact steps_le _ hr

end H75094
