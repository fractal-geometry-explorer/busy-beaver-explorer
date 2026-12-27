import TM.MapOrbit
import TM.Fin

/-!
# Counters on digit words, many visits at once

For machines whose tape, seen from its growing end, is a word over the pairs `Y = 11` and `X = 10`, read as digits (the
lengths of the runs of `Y` between the `X`s).  A visit of the growing end in state `F` turns the word `S` into `G S`, one
pair longer, and

    G (a T) = 0^a h(T),   h() = 2,   h(0 a T) = (3 + a) T,   h(k T) = 1 + G^k(2 + T)  for k ≥ 1.

`Moves` lists the few moves this needs; `Hit.*` proves the recursion from them, over any tape to the left.  A unit `1 0`
passes every hit on, and many short words `P` come back to `(1 0)^u P` after `p` hits, having passed `c` hits on
(`Rule`, found by any search and checked by `Rule.ok`, which runs the recursion on `P` alone).  `hits rules f k W` then makes
`k` hits at once on a word with run-length coded units, where `k` may have thousands of digits; `hits_sound`.

A hit that reaches the last digit in state `D` is outside the recursion; there `hits` returns `none`.

The step counts are lower bounds: crossing `n` units takes at least `n` steps (`Hits.units`).
-/

namespace TM.DigitVisit

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- A run of at least `s` steps. -/
def Run (s : Nat) (c c' : Cfg Q) : Prop := ∃ n, s ≤ n ∧ steps δ n c = some c'

variable {δ}

theorem Run.trans {s t : Nat} {a b c : Cfg Q} (h₁ : Run δ s a b) (h₂ : Run δ t b c) : Run δ (s + t) a c := by
  obtain ⟨n, hn, e⟩ := h₁
  obtain ⟨m, hm, e'⟩ := h₂
  exact ⟨n + m, by omega, steps_seq δ e e'⟩

theorem Run.le {s t : Nat} {a b : Cfg Q} (h : Run δ s a b) (l : t ≤ s) : Run δ t a b :=
  let ⟨n, hn, e⟩ := h; ⟨n, by omega, e⟩

theorem Run.of {n : Nat} {a b : Cfg Q} (h : steps δ n a = some b) : Run δ n a b := ⟨n, Nat.le_refl _, h⟩

theorem Run.refl (a : Cfg Q) : Run δ 0 a a := ⟨0, Nat.le_refl _, rfl⟩

variable (δ)

/-- The moves of the head: `F` turns round on a blank pair and swaps `X` and `Y` on its way to the left, `B` runs right over
`Y`, turns at `X X`, erases a digit, and turns at the blank end. -/
structure Moves (F B : Q) : Prop where
  reflect : ∀ L R : Tape, Run δ 1 ⟨cons false L, cons false R, F⟩ ⟨cons true (cons true L), R, B⟩
  flipX : ∀ (b : Bool) (L R : Tape), Run δ 1 ⟨cons true (cons b L), cons false R, F⟩ ⟨L, cons b (cons true (cons true R)), F⟩
  flipY : ∀ (b : Bool) (L R : Tape), Run δ 1 ⟨cons true (cons b L), cons true R, F⟩ ⟨L, cons b (cons true (cons false R)), F⟩
  right : ∀ L R : Tape, Run δ 1 ⟨L, cons true R, B⟩ ⟨cons true L, R, B⟩
  turn : ∀ (b : Bool) (L R : Tape), Run δ 1 ⟨cons true (cons true (cons b L)), app [true, false, true, false] R, B⟩
    ⟨L, cons b (app [true, true, true, true, true, true] R), F⟩
  digit1 : ∀ L R : Tape, Run δ 1 ⟨cons true (cons true L), app [true, false, true, true, true, false] R, B⟩
    ⟨app [true, true, true, true, true, true, false, true] L, R, B⟩
  digit : ∀ (k : Nat) (L R : Tape), Run δ 1
    ⟨cons true (cons true L), cons true (cons false (rep (k + 2) [true, true] (cons true (cons false R)))), B⟩
    ⟨app [true, true, true, true, true, true, false] (rep k [false, false] (app [false, false, true] L)), R, B⟩
  last : ∀ (b : Bool) (L : Tape), Run δ 1 ⟨cons true (cons true (cons b L)), blank, B⟩
    ⟨L, cons b (app [true, true, true, true] blank), F⟩

/-! ## Words of digits -/

/-- The tape of the digits behind the first one: each comes after an `X`. -/
def dt : List Nat → Tape
  | [] => blank
  | a :: T => cons true (cons false (rep a [true, true] (dt T)))

/-- The tape of a word of digits. -/
def dw : List Nat → Tape
  | [] => blank
  | a :: T => rep a [true, true] (dt T)

theorem dt_cons (a : Nat) (T : List Nat) : dt (a :: T) = cons true (cons false (dw (a :: T))) := rfl

theorem dw_add (a b : Nat) (T : List Nat) : dw ((a + b) :: T) = rep a [true, true] (dw (b :: T)) := rep_add _ _ _ _

theorem dw_zeros (a : Nat) : ∀ {T : List Nat}, T ≠ [] → dw (List.replicate a 0 ++ T) = rep a [true, false] (dw T)
  | [], h => absurd rfl h
  | d :: T, _ => by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [List.replicate_succ, List.cons_append, rep_succ, ← ih]
      cases a <;> rfl

/-- A hit of the word `T`, over any tape to the left: `B` behind a `Y` in front of it, back in `F` on the left of that `Y`. -/
def Hit (F B : Q) (s : Nat) (T T' : List Nat) : Prop := T' ≠ [] ∧ ∀ (b : Bool) (L : Tape),
  Run δ s ⟨cons true (cons true (cons b L)), dt T, B⟩ ⟨L, cons b (dw T'), F⟩

/-- A visit of the word `S`, `F` on a blank pair in front of it (`Vis.run`): the hit of the word behind the first digit. -/
def Vis (F B : Q) (s : Nat) (S S' : List Nat) : Prop := ∃ a T T', S = a :: T ∧ S' = List.replicate a 0 ++ T' ∧ Hit δ F B s T T'

/-- `k` of them in a row. -/
def Chain {α : Type} (R : Nat → α → α → Prop) : Nat → Nat → α → α → Prop
  | s, 0, a, b => s = 0 ∧ a = b
  | s, k + 1, a, b => ∃ s₁ s₂ m, s ≤ s₁ + s₂ ∧ R s₁ a m ∧ Chain R s₂ k m b

abbrev Hits (F B : Q) := Chain (Hit δ F B)
abbrev Viss (F B : Q) := Chain (Vis δ F B)

variable {δ}

theorem Chain.le {α : Type} {R : Nat → α → α → Prop} {s t k : Nat} {a b : α} (h : Chain R s k a b) (l : t ≤ s) :
    Chain R t k a b := by
  cases k with
  | zero => exact ⟨by have := h.1; omega, h.2⟩
  | succ k => obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h; exact ⟨s₁, s₂, m, by omega, h₁, h₂⟩

theorem Chain.one {α : Type} {R : Nat → α → α → Prop} {s : Nat} {a b : α} (h : R s a b) : Chain R s 1 a b :=
  ⟨s, 0, b, by omega, h, rfl, rfl⟩

theorem Chain.add {α : Type} {R : Nat → α → α → Prop} {k j : Nat} : ∀ {s t : Nat} {a b c : α}, Chain R s k a b →
    Chain R t j b c → Chain R (s + t) (k + j) a c := by
  induction k with
  | zero => intro s t a b c h h'; obtain ⟨rfl, rfl⟩ := h; simpa using h'
  | succ k ih =>
    intro s t a b c h h'
    obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h
    rw [show k + 1 + j = (k + j) + 1 by omega]
    exact ⟨s₁, s₂ + t, m, by omega, h₁, ih h₂ h'⟩

theorem Chain.split {α : Type} {R : Nat → α → α → Prop} {k j : Nat} : ∀ {s : Nat} {a c : α}, Chain R s (k + j) a c →
    ∃ s₁ s₂ b, s ≤ s₁ + s₂ ∧ Chain R s₁ k a b ∧ Chain R s₂ j b c := by
  induction k with
  | zero => intro s a c h; exact ⟨0, s, a, by omega, ⟨rfl, rfl⟩, by simpa using h⟩
  | succ k ih =>
    intro s a c h
    rw [show k + 1 + j = (k + j) + 1 by omega] at h
    obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h
    obtain ⟨t₁, t₂, b, e', g₁, g₂⟩ := ih h₂
    exact ⟨s₁ + t₁, t₂, b, by omega, ⟨s₁, t₁, m, Nat.le_refl _, h₁, g₁⟩, g₂⟩

/-! ## The recursion on the machine -/

section
variable {F B : Q} (M : Moves δ F B)
include M

theorem right_run (a : Nat) : ∀ (m : Nat) (L R : Tape),
    Run δ 0 ⟨rep m [true, true] L, rep a [true, true] R, B⟩ ⟨rep (m + a) [true, true] L, R, B⟩ := by
  induction a with
  | zero => intro m L R; exact Run.refl _
  | succ a ih =>
    intro m L R
    have h := ((M.right (rep m [true, true] L) (cons true (rep a [true, true] R))).trans
      (M.right (cons true (rep m [true, true] L)) (rep a [true, true] R))).trans (ih (m + 1) L R)
    rw [show m + (a + 1) = m + 1 + a by omega]
    exact h.le (by omega)

theorem back_run (n : Nat) : ∀ (b : Bool) (L R : Tape),
    Run δ 0 ⟨cons true (rep n [true, true] (cons b L)), cons true R, F⟩ ⟨L, cons b (rep (n + 1) [true, false] R), F⟩ := by
  induction n with
  | zero => intro b L R; exact (M.flipY b L R).le (by omega)
  | succ n ih =>
    intro b L R
    have h := (M.flipY true (cons true (rep n [true, true] (cons b L))) R).trans (ih b L (cons true (cons false R)))
    have e : rep (n + 1) [true, false] (cons true (cons false R)) = rep (n + 1 + 1) [true, false] R :=
      rep_app_comm (n + 1) [true, false] R
    rw [e] at h
    exact h.le (by omega)

/-- `B` behind `j + 1` pairs `Y`, a visit under way. -/
theorem mid_run {s a j : Nat} {T T' : List Nat} (h : Hit δ F B s T T') (b : Bool) (L : Tape) :
    Run δ s ⟨rep (j + 1) [true, true] (cons b L), dw (a :: T), B⟩ ⟨L, cons b (dw (List.replicate (j + a) 0 ++ T')), F⟩ := by
  have h₁ := right_run M a (j + 1) (cons b L) (dt T)
  rw [dw_zeros _ h.1]
  rw [show j + 1 + a = (j + a) + 1 by omega] at h₁
  cases e : j + a with
  | zero =>
    rw [e] at h₁
    exact (h₁.trans (h.2 b L)).le (by omega)
  | succ n =>
    rw [e] at h₁
    exact ((h₁.trans (h.2 true (cons true (rep n [true, true] (cons b L))))).trans
      (back_run M n b L (dw T'))).le (by omega)

theorem Vis.run {s : Nat} {S S' : List Nat} (h : Vis δ F B s S S') (b : Bool) (L : Tape) :
    Run δ s ⟨cons false (cons b L), cons false (dw S), F⟩ ⟨L, cons b (dw S'), F⟩ := by
  obtain ⟨a, T, T', rfl, rfl, h⟩ := h
  have := (M.reflect (cons b L) (dw (a :: T))).trans (mid_run M (a := a) (j := 0) h b L)
  rw [show 0 + a = a by omega] at this
  exact this.le (by omega)

/-- `k` visits over `k` blank pairs. -/
theorem viss_run {k : Nat} : ∀ {s : Nat} {S S' : List Nat}, Viss δ F B s k S S' → ∀ L : Tape,
    Run δ s ⟨rep k [false, false] L, cons false (dw S), F⟩ ⟨L, cons false (dw S'), F⟩ := by
  induction k with
  | zero => intro s S S' h L; obtain ⟨rfl, rfl⟩ := h; exact Run.refl _
  | succ k ih =>
    intro s S S' h L
    obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h
    exact ((h₁.run M false (rep k [false, false] L)).trans (ih h₂ L)).le e

theorem Hit.nil : Hit δ F B 0 [] [2] := ⟨by simp, fun b L => (M.last b L).le (by omega)⟩

theorem Hit.zero (a : Nat) (T : List Nat) : Hit δ F B 0 (0 :: a :: T) ((3 + a) :: T) := by
  refine ⟨by simp, fun b L => ?_⟩
  rw [dw_add]
  exact (M.turn b L (dw (a :: T))).le (by omega)

/-- A digit `k + 1` sends `k + 1` visits into the rest. -/
theorem Hit.pos {k s a d : Nat} {T T' : List Nat} (h : Viss δ F B s (k + 1) ((2 + a) :: T) (d :: T')) :
    Hit δ F B (s + 1) ((k + 1) :: a :: T) ((d + 1) :: T') := by
  refine ⟨by simp, fun b L => ?_⟩
  obtain ⟨s₁, s₂, m, e, ⟨a', U, U', e₁, rfl, h₁⟩, h₂⟩ := h
  injection e₁ with e₁ e₂
  subst e₁ e₂
  have fin := M.flipX b L (dw (d :: T'))
  have e₃ : dw ((d + 1) :: T') = cons true (cons true (dw (d :: T'))) := rfl
  rw [e₃]
  cases k with
  | zero =>
    obtain ⟨rfl, h₂⟩ := h₂
    have g := (M.digit1 (cons b L) (dw (a :: T))).trans (mid_run M (a := a) (j := 2) h₁ false (cons true (cons b L)))
    rw [h₂] at g
    exact (g.trans fin).le (by omega)
  | succ k =>
    have g := (M.digit k (cons b L) (dw (a :: T))).trans
      (mid_run M (a := a) (j := 2) h₁ false (rep k [false, false] (app [false, false, true] (cons b L))))
    have e₄ : rep k [false, false] (app [false, false, true] (cons b L)) = rep (k + 1) [false, false] (cons true (cons b L)) :=
      rep_app_comm k [false, false] (cons true (cons b L))
    rw [e₄] at g
    exact ((g.trans (viss_run M h₂ (cons true (cons b L)))).trans fin).le (by omega)

end

/-- `n` units `1 0` in front of a word. -/
def units : Nat → List Nat → List Nat
  | 0, T => T
  | n + 1, T => 1 :: 0 :: units n T

theorem units_add (a b : Nat) (T : List Nat) : units (a + b) T = units a (units b T) := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [show a + 1 + b = (a + b) + 1 by omega, units, units, ih]

theorem units_append (n : Nat) (S T : List Nat) : units n S ++ T = units n (S ++ T) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [units, units, List.cons_append, List.cons_append, ih]

section
variable {F B : Q} (M : Moves δ F B)
include M

theorem Hit.units {s : Nat} {T T' : List Nat} (h : Hit δ F B s T T') (n : Nat) :
    Hit δ F B (s + n) (units n T) (units n T') := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have v : Vis δ F B (s + n) (2 :: DigitVisit.units n T) (0 :: 0 :: DigitVisit.units n T') := ⟨2, _, _, rfl, rfl, ih⟩
    exact Hit.pos M (k := 0) (a := 0) (Chain.one v)

theorem Hits.units (n : Nat) {k : Nat} : ∀ {s : Nat} {T T' : List Nat}, Hits δ F B s k T T' →
    Hits δ F B (s + k * n) k (units n T) (units n T') := by
  induction k with
  | zero => intro s T T' h; obtain ⟨rfl, rfl⟩ := h; exact ⟨by simp, rfl⟩
  | succ k ih =>
    intro s T T' h
    obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h
    exact ⟨_, _, _, by rw [Nat.succ_mul]; omega, h₁.units M n, ih h₂⟩

end

/-! ## Rules: a short word whose rest is unknown -/

/-- `k` visits of a word given one hit of a word; the second number counts the hits passed on to the unknown rest. -/
def feedV (h : List Nat → Option (List Nat × Nat)) : Nat → List Nat → Option (List Nat × Nat)
  | 0, S => some (S, 0)
  | _ + 1, [] => none
  | k + 1, a :: T =>
    match h T with
    | none => none
    | some (T', c) =>
      match feedV h k (List.replicate a 0 ++ T') with
      | none => none
      | some (S', c') => some (S', c + c')

/-- One hit of a word in front of an unknown rest; `none` if the rest must be known (or the fuel is too small). -/
def feed : Nat → List Nat → Option (List Nat × Nat)
  | _, [] => some ([], 1)
  | _, 0 :: a :: T => some ((3 + a) :: T, 0)
  | f + 1, (k + 1) :: a :: T =>
    match feedV (feed f) (k + 1) ((2 + a) :: T) with
    | some (d :: T', c) => some ((d + 1) :: T', c)
    | _ => none
  | _, _ => none

/-- `p` hits. -/
def feeds : Nat → List Nat → Option (List Nat × Nat)
  | 0, P => some (P, 0)
  | p + 1, P =>
    match feed 1000 P with
    | none => none
    | some (P', c) =>
      match feeds p P' with
      | none => none
      | some (P'', c') => some (P'', c + c')

variable (δ) in
/-- `P` in front of any rest becomes `P'` when `R` is done, the rest having `c` hits. -/
def Feeds (F B : Q) (R : Nat → List Nat → List Nat → Prop) (c : Nat) (P P' : List Nat) : Prop :=
  ∀ s T T', Hits δ F B s c T T' → R s (P ++ T) (P' ++ T')

theorem feedV_sound {F B : Q} {h : List Nat → Option (List Nat × Nat)}
    (H : ∀ P P' c, h P = some (P', c) → Feeds δ F B (Hit δ F B) c P P') (k : Nat) :
    ∀ P P' c, feedV h k P = some (P', c) → Feeds δ F B (fun s => Viss δ F B s k) c P P' := by
  induction k with
  | zero =>
    intro P P' c e s T T' hT
    simp only [feedV, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro P P' c e s T T' hT
    cases P with
    | nil => cases e
    | cons a P =>
      simp only [feedV] at e
      split at e
      · cases e
      · rename_i P₁ c₁ e₁
        split at e
        · cases e
        · rename_i P₂ c₂ e₂
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          obtain ⟨s₁, s₂, U, l, g₁, g₂⟩ := hT.split
          exact ⟨s₁, s₂, _, l, ⟨a, P ++ T, P₁ ++ U, rfl, by rw [List.append_assoc], H _ _ _ e₁ _ _ _ g₁⟩, ih _ _ _ e₂ _ _ _ g₂⟩

section
variable {F B : Q} (M : Moves δ F B)
include M

theorem feed_sound (f : Nat) : ∀ P P' c, feed f P = some (P', c) → Feeds δ F B (Hit δ F B) c P P' := by
  induction f with
  | zero =>
    intro P P' c e s T T' hT
    match P, e with
    | [], e =>
      simp only [feed, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨s₁, s₂, m, l, h, rfl, rfl⟩ := hT
      exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
    | 0 :: a :: P, e =>
      simp only [feed, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := hT
      exact Hit.zero M a (P ++ T)
    | [_ + 1], e => simp [feed] at e
    | (_ + 1) :: _ :: _, e => simp [feed] at e
    | [0], e => simp [feed] at e
  | succ f ih =>
    intro P P' c e s T T' hT
    match P, e with
    | [], e =>
      simp only [feed, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨s₁, s₂, m, l, h, rfl, rfl⟩ := hT
      exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
    | 0 :: a :: P, e =>
      simp only [feed, Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      obtain ⟨rfl, rfl⟩ := hT
      exact Hit.zero M a (P ++ T)
    | [_ + 1], e => simp [feed] at e
    | [0], e => simp [feed] at e
    | (k + 1) :: a :: P, e =>
      simp only [feed] at e
      split at e
      · rename_i d P₁ c₁ e₁
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        have h := Hit.pos M (feedV_sound ih _ _ _ _ e₁ _ _ _ hT)
        exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
      · cases e

theorem feeds_sound (p : Nat) : ∀ P P' c, feeds p P = some (P', c) → Feeds δ F B (fun s => Hits δ F B s p) c P P' := by
  induction p with
  | zero =>
    intro P P' c e s T T' hT
    simp only [feeds, Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨rfl, rfl⟩ := hT
    exact ⟨rfl, rfl⟩
  | succ p ih =>
    intro P P' c e s T T' hT
    simp only [feeds] at e
    split at e
    · cases e
    · rename_i P₁ c₁ e₁
      split at e
      · cases e
      · rename_i P₂ c₂ e₂
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨s₁, s₂, U, l, g₁, g₂⟩ := hT.split
        exact ⟨s₁, s₂, _, l, feed_sound M _ _ _ _ e₁ _ _ _ g₁, ih _ _ _ e₂ _ _ _ g₂⟩

end

/-- After `p` hits `pre` is `u` units and `pre` again, and `c` hits have gone on to the rest. -/
structure Rule where
  pre : List Nat
  p : Nat
  u : Nat
  c : Nat

def Rule.ok (r : Rule) : Bool := decide (0 < r.p) && decide (feeds r.p r.pre = some (units r.u r.pre, r.c))

theorem Rule.many {F B : Q} (M : Moves δ F B) {r : Rule} (h : r.ok = true) (q : Nat) : ∀ {s : Nat} {T T' : List Nat},
    Hits δ F B s (q * r.c) T T' → Hits δ F B s (q * r.p) (r.pre ++ T) (units (q * r.u) (r.pre ++ T')) := by
  simp only [Rule.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  induction q with
  | zero => intro s T T' hT; simp only [Nat.zero_mul] at hT ⊢; obtain ⟨rfl, rfl⟩ := hT; exact ⟨rfl, rfl⟩
  | succ q ih =>
    intro s T T' hT
    rw [Nat.succ_mul, Nat.add_comm] at hT ⊢
    obtain ⟨s₁, s₂, U, l, g₁, g₂⟩ := hT.split
    have h₁ := feeds_sound M _ _ _ _ h.2 _ _ _ g₁
    have h₂ := Hits.units M r.u (ih g₂)
    rw [units_append] at h₁
    rw [Nat.succ_mul, Nat.add_comm (q * r.u), units_add]
    exact (h₁.add h₂).le (by omega)

/-! ## The program -/

/-- A word of digits with its units counted. -/
inductive Word where
  | nil
  | d (a : Nat) (W : Word)
  | u (n : Nat) (W : Word)
  deriving DecidableEq, Repr

namespace Word

def digits : Word → List Nat
  | nil => []
  | d a W => a :: W.digits
  | u n W => units n W.digits

def pushU (n : Nat) : Word → Word
  | u m W => u (n + m) W
  | W => if n = 0 then W else u n W

/-- A digit in front; `1 0` becomes a unit. -/
def pushD (a : Nat) : Word → Word
  | d 0 W => if a = 1 then W.pushU 1 else d a (d 0 W)
  | W => d a W

def pushL : List Nat → Word → Word
  | [], W => W
  | a :: l, W => (pushL l W).pushD a

def zeros : Nat → Word → Word
  | 0, W => W
  | a + 1, W => zeros a (W.pushD 0)

/-- The first digit and the rest. -/
def pop : Word → Option (Nat × Word)
  | nil => none
  | d a W => some (a, W)
  | u 0 W => W.pop
  | u (n + 1) W => some (1, d 0 (if n = 0 then W else u n W))

/-- The rest after the digits `l`, if the word begins with them. -/
def strip : List Nat → Word → Option Word
  | [], W => some W
  | a :: l, W =>
    match W.pop with
    | none => none
    | some (b, W) => if a = b then strip l W else none

theorem digits_pushU (n : Nat) (W : Word) : (W.pushU n).digits = units n W.digits := by
  cases W with
  | u m W => exact units_add n m _
  | nil => by_cases h : n = 0 <;> simp [pushU, h, digits, units]
  | d a W => by_cases h : n = 0 <;> simp [pushU, h, digits, units]

theorem digits_pushD (a : Nat) (W : Word) : (W.pushD a).digits = a :: W.digits := by
  unfold pushD
  split
  · split
    · rename_i h; rw [digits_pushU, h]; rfl
    · rfl
  · rfl

theorem digits_pushL (l : List Nat) (W : Word) : (pushL l W).digits = l ++ W.digits := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [pushL, digits_pushD, ih]; rfl

theorem digits_zeros (a : Nat) : ∀ W : Word, (zeros a W).digits = List.replicate a 0 ++ W.digits := by
  induction a with
  | zero => intro W; rfl
  | succ a ih =>
    intro W
    rw [zeros, ih, digits_pushD, List.replicate_succ', List.append_assoc]; rfl

theorem digits_pop : ∀ {W : Word} {a : Nat} {T : Word}, W.pop = some (a, T) → W.digits = a :: T.digits
  | d a W, b, T, h => by simp only [pop, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; rfl
  | u 0 W, b, T, h => by rw [pop] at h; exact digits_pop (W := W) h
  | u (n + 1) W, b, T, h => by
    simp only [pop, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    by_cases e : n = 0 <;> simp [e, digits, units]

theorem digits_strip (l : List Nat) : ∀ {W T : Word}, strip l W = some T → W.digits = l ++ T.digits := by
  induction l with
  | nil => intro W T h; simp only [strip, Option.some.injEq] at h; rw [h]; rfl
  | cons a l ih =>
    intro W T h
    simp only [strip] at h
    split at h
    · cases h
    · rename_i b W' e
      split at h
      · rename_i e'; rw [digits_pop e, ih h, e']; rfl
      · cases h

end Word

open Word

/-- `k` visits given one hit. -/
def visits (h : Word → Option Word) : Nat → Word → Option Word
  | 0, S => some S
  | k + 1, S =>
    match S.pop with
    | none => none
    | some (a, T) =>
      match h T with
      | none => none
      | some T' => visits h k (T'.zeros a)

/-- One hit; `none` at the last digit. -/
def hit : Nat → Word → Option Word
  | 0, _ => none
  | f + 1, W =>
    match W with
    | .nil => some (.d 2 .nil)
    | .u n T => (hit f T).map (pushU n)
    | .d a T =>
      match T.pop with
      | none => none
      | some (b, T) =>
        match a with
        | 0 => some (T.pushD (3 + b))
        | k + 1 =>
          match visits (hit f) (k + 1) (T.pushD (2 + b)) with
          | none => none
          | some S =>
            match S.pop with
            | none => none
            | some (e, T') => some (T'.pushD (e + 1))

/-- The first rule that applies to at least one cycle. -/
def find (k : Nat) (W : Word) : List Rule → Option (Rule × Word)
  | [] => none
  | r :: l =>
    if r.p ≤ k then
      match strip r.pre W with
      | some T => some (r, T)
      | none => find k W l
    else find k W l

/-- `k` hits, and a lower bound of the steps. -/
def hits (rules : List Rule) : Nat → Nat → Word → Option (Word × Nat)
  | 0, _, _ => none
  | f + 1, k, W =>
    if k = 0 then some (W, 0) else
    match W with
    | .u n T => (hits rules f k T).map fun x => (x.1.pushU n, x.2 + k * n)
    | W =>
      match find k W rules with
      | some (r, T) =>
        match hits rules f (k / r.p * r.c) T with
        | none => none
        | some (T', s) =>
          match hits rules f (k % r.p) (pushL r.pre T') with
          | none => none
          | some (W', s') => some (W'.pushU (k / r.p * r.u), s + s')
      | none =>
        match hit f W with
        | none => none
        | some W' => hits rules f (k - 1) W'

theorem visits_sound {F B : Q} {h : Word → Option Word} (H : ∀ W W', h W = some W' → Hit δ F B 0 W.digits W'.digits)
    (k : Nat) : ∀ S S', visits h k S = some S' → Viss δ F B 0 k S.digits S'.digits := by
  induction k with
  | zero => intro S S' e; simp only [visits, Option.some.injEq] at e; exact ⟨rfl, by rw [e]⟩
  | succ k ih =>
    intro S S' e
    simp only [visits] at e
    split at e
    · cases e
    · rename_i a T e₁
      split at e
      · cases e
      · rename_i T' e₂
        exact ⟨0, 0, _, by omega, ⟨a, _, _, digits_pop e₁, digits_zeros _ _, H _ _ e₂⟩, ih _ _ e⟩

section
variable {F B : Q} (M : Moves δ F B)
include M

theorem hit_sound (f : Nat) : ∀ W W', hit f W = some W' → Hit δ F B 0 W.digits W'.digits := by
  induction f with
  | zero => intro W W' e; cases e
  | succ f ih =>
    intro W W' e
    cases W with
    | nil => simp only [hit, Option.some.injEq] at e; rw [← e]; exact Hit.nil M
    | u n T =>
      simp only [hit, Option.map_eq_some_iff] at e
      obtain ⟨T', e, rfl⟩ := e
      have h := (ih _ _ e).units M n
      rw [digits_pushU]
      exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩
    | d a T =>
      simp only [hit] at e
      split at e
      · cases e
      · rename_i b U e₁
        have e₀ : (Word.d a T).digits = a :: b :: U.digits := by rw [digits, digits_pop e₁]
        rw [e₀]
        split at e
        · simp only [Option.some.injEq] at e
          rw [← e, digits_pushD]
          exact Hit.zero M _ _
        · split at e
          · cases e
          · rename_i S e₂
            split at e
            · cases e
            · rename_i g T' e₃
              simp only [Option.some.injEq] at e
              have h := visits_sound ih _ _ _ e₂
              rw [digits_pushD, digits_pop e₃] at h
              rw [← e, digits_pushD]
              have h := Hit.pos M h
              exact ⟨h.1, fun b L => (h.2 b L).le (by omega)⟩

theorem hits_sound {rules : List Rule} (ok : rules.all Rule.ok = true) (f : Nat) : ∀ k W W' s,
    hits rules f k W = some (W', s) → Hits δ F B s k W.digits W'.digits := by
  have okf : ∀ (k : Nat) (W : Word) (l : List Rule), l.all Rule.ok = true → ∀ r T, find k W l = some (r, T) →
      r.ok = true ∧ W.digits = r.pre ++ T.digits := by
    intro k W l
    induction l with
    | nil => intro _ r T e; cases e
    | cons r₀ l il =>
      intro h r T e
      simp only [List.all_cons, Bool.and_eq_true] at h
      simp only [find] at e
      split at e
      · split at e
        · rename_i U e₁
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          exact ⟨h.1, digits_strip _ e₁⟩
        · exact il h.2 r T e
      · exact il h.2 r T e
  induction f with
  | zero => intro k W W' s e; cases e
  | succ f ih =>
    intro k W W' s e
    simp only [hits] at e
    split at e
    · rename_i h0
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rw [h0]
      exact ⟨rfl, rfl⟩
    · rename_i h0
      split at e
      · rename_i n T
        simp only [Option.map_eq_some_iff] at e
        obtain ⟨⟨T', s'⟩, e, e'⟩ := e
        simp only [Prod.mk.injEq] at e'
        obtain ⟨rfl, rfl⟩ := e'
        rw [digits_pushU]
        exact Hits.units M n (ih _ _ _ _ e)
      · split at e
        · rename_i r T e₁
          obtain ⟨hr, hW⟩ := okf _ _ _ ok _ _ e₁
          split at e
          · cases e
          · rename_i T' s₁ e₂
            split at e
            · cases e
            · rename_i V s₂ e₃
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              have h₁ := Rule.many M hr _ (ih _ _ _ _ e₂)
              have h₂ := Hits.units M (k / r.p * r.u) (ih _ _ _ _ e₃)
              rw [digits_pushL] at h₂
              rw [hW, digits_pushU]
              have h := h₁.add h₂
              rw [Nat.mul_comm (k / r.p) r.p, Nat.div_add_mod] at h
              exact h.le (by omega)
        · split at e
          · cases e
          · rename_i V e₂
            have h := (Chain.one (hit_sound M _ _ _ e₂)).add (ih _ _ _ _ e)
            rw [show 1 + (k - 1) = k by omega] at h
            exact h.le (by omega)

/-- Behind `0 0 0` at the growing end every second visit is a hit. -/
theorem viss_top {k : Nat} : ∀ {s : Nat} {T T' : List Nat}, Hits δ F B s k T T' →
    Viss δ F B s (2 * k) (0 :: 0 :: 0 :: T) (0 :: 0 :: 0 :: T') := by
  induction k with
  | zero => intro s T T' h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro s T T' h
    obtain ⟨s₁, s₂, m, e, h₁, h₂⟩ := h
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega]
    exact ⟨0, s, 3 :: T, by omega, ⟨0, _, _, rfl, rfl, Hit.zero M 0 T⟩, s₁, s₂, _, e, ⟨3, _, _, rfl, rfl, h₁⟩, ih h₂⟩

end

/-! ## A long run -/

/-- `n` visits, and then twice `k` more for each `k` of a list, behind `0 0 0`; the last two numbers are the steps. -/
def climb (rules : List Rule) (f : Nat) : List Nat → Word → Nat → Option (Word × Nat)
  | [], W, s => some (W, s)
  | k :: l, W, s =>
    match hits rules f k W with
    | none => none
    | some (W', s') => climb rules f l W' (s + s')

theorem rep_blank (k : Nat) : rep k [false, false] blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih => rw [rep_succ, ih, app_cons, app_cons, app_nil, cons_false_blank, cons_false_blank]

/-- The machine at the growing end in front of the word `S`. -/
def top (F : Q) (S : List Nat) : Cfg Q := ⟨blank, cons false (dw S), F⟩

section
variable {F B : Q} (M : Moves δ F B)
include M

theorem top_run {s k : Nat} {S S' : List Nat} (h : Viss δ F B s k S S') : Run δ s (top F S) (top F S') := by
  have := viss_run M h blank
  rwa [rep_blank] at this

theorem climb_sound {rules : List Rule} (ok : rules.all Rule.ok = true) (f : Nat) (l : List Nat) : ∀ (W W' : Word) (s s' : Nat)
    (c : Cfg Q), climb rules f l W s = some (W', s') → Run δ s c (top F (0 :: 0 :: 0 :: W.digits)) →
    Run δ s' c (top F (0 :: 0 :: 0 :: W'.digits)) := by
  induction l with
  | nil => intro W W' s s' c e h; simp only [climb, Option.some.injEq, Prod.mk.injEq] at e; obtain ⟨rfl, rfl⟩ := e; exact h
  | cons k l ih =>
    intro W W' s s' c e h
    simp only [climb] at e
    split at e
    · cases e
    · rename_i V t e₁
      exact ih _ _ _ _ c e (h.trans (top_run M (viss_top M (hits_sound M ok _ _ _ _ _ e₁))))

/-- `n` visits one by one. -/
theorem visits_run {f n : Nat} {S S' : Word} (h : visits (hit f) n S = some S') :
    Run δ 0 (top F S.digits) (top F S'.digits) := top_run M (visits_sound (hit_sound M f) _ _ _ h)

end

/-- No halt within the steps of a run. -/
theorem Run.prefix {s N : Nat} {c c' : Cfg Q} (h : Run δ s c c') (l : N ≤ s) : ∃ d, steps δ N c = some d := by
  obtain ⟨n, hn, e⟩ := h
  cases hd : steps δ N c with
  | some d => exact ⟨d, rfl⟩
  | none =>
    exfalso
    have : ∀ (a b : Nat) (x : Cfg Q), steps δ a x = none → steps δ (a + b) x = none := by
      intro a b
      induction a with
      | zero => intro x hx; cases hx
      | succ a ih =>
        intro x hx
        rw [show a + 1 + b = (a + b) + 1 by omega]
        simp only [steps] at hx ⊢
        split at hx
        · rfl
        · exact ih _ hx
    have g := this N (n - N) c hd
    rw [show N + (n - N) = n by omega, e] at g
    cases g

/-! ## The start, as a finite tape -/

/-- The cells behind the first digit. -/
def cellsT : List Nat → List Bool
  | [] => []
  | a :: T => true :: false :: (List.replicate (2 * a) true ++ cellsT T)

/-- The cells of a word. -/
def cells : List Nat → List Bool
  | [] => []
  | a :: T => List.replicate (2 * a) true ++ cellsT T

theorem app_pairs (a : Nat) (l : List Bool) (s : Tape) :
    app (List.replicate (2 * a) true ++ l) s = rep a [true, true] (app l s) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by omega, List.replicate_succ, List.replicate_succ, rep_succ, ← ih]; rfl

theorem app_cellsT : ∀ T : List Nat, app (cellsT T) blank = dt T
  | [] => rfl
  | a :: T => by rw [cellsT, app_cons, app_cons, app_pairs, app_cellsT T]; rfl

theorem app_cells : ∀ S : List Nat, app (cells S) blank = dw S
  | [] => rfl
  | a :: T => by rw [cells, app_pairs, app_cellsT T]; rfl

/-- The same cells up to blanks at the end. -/
def same : List Bool → List Bool → Bool
  | [], l => l.all (!·)
  | l, [] => l.all (!·)
  | a :: l, b :: m => a == b && same l m

theorem app_blanks : ∀ l : List Bool, l.all (!·) = true → app l blank = blank
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [app_cons, app_blanks l h.2, h.1, cons_false_blank]

theorem app_same : ∀ l m : List Bool, same l m = true → app l blank = app m blank
  | [], m, h => by rw [same] at h; exact (app_blanks m h).symm
  | a :: l, [], h => by rw [same] at h; exact app_blanks _ h; simp
  | a :: l, b :: m, h => by
    simp only [same, Bool.and_eq_true, beq_iff_eq] at h
    rw [app_cons, app_cons, app_same l m h.2, h.1]

/-- A finite tape is the machine at the growing end in front of `S`. -/
def isTop [DecidableEq Q] (F : Q) (S : List Nat) (c : FCfg Q) : Bool :=
  c.l.all (!·) && same c.r (false :: cells S) && decide (c.st = F)

theorem isTop_eq [DecidableEq Q] {F : Q} {S : List Nat} {c : FCfg Q} (h : isTop F S c = true) : c.toCfg = top F S := by
  simp only [isTop, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h₁, h₂⟩, h₃⟩ := h
  simp only [FCfg.toCfg, top, app_blanks _ h₁, app_same _ _ h₂, h₃, app_cons, app_cells]

/-! ## From a finite tape to a long run -/

/-- The word of pairs in a list of cells: how many `Y` before the next `X`. -/
def read : Nat → List Bool → List Nat
  | a, true :: true :: l => read (a + 1) l
  | a, true :: false :: l => a :: read 0 l
  | a, _ => [a]

/-- Read the word in front of the machine, make `v` visits one by one, then those of `climb`: the word behind `0 0 0`, and a
lower bound of the steps. -/
def jump [DecidableEq Q] (F : Q) (rules : List Rule) (f v : Nat) (l : List Nat) (c : FCfg Q) : Option (Word × Nat) :=
  let S := pushL (read 0 c.r.tail) .nil
  if isTop F S.digits c && rules.all Rule.ok then
    match visits (hit f) v S with
    | none => none
    | some S =>
      match strip [0, 0, 0] S with
      | none => none
      | some W => climb rules f l W 0
  else none

/-- The finite tape after `jump` and `v'` more visits, one by one. -/
def hop [DecidableEq Q] (F : Q) (rules : List Rule) (f v : Nat) (l : List Nat) (v' : Nat) (c : FCfg Q) : Option (FCfg Q) :=
  match jump F rules f v l c with
  | none => none
  | some (W, _) =>
    match visits (hit f) v' (pushL [0, 0, 0] W) with
    | none => none
    | some S => some ⟨[], false :: cells S.digits, F⟩

/-- `jump` makes at least `N` steps. -/
def far [DecidableEq Q] (F : Q) (rules : List Rule) (f v : Nat) (l : List Nat) (N : Nat) (c : FCfg Q) : Bool :=
  match jump F rules f v l c with
  | none => false
  | some (_, s) => decide (N ≤ s)

section
variable [DecidableEq Q] {F B : Q} (M : Moves δ F B)
include M

theorem jump_sound {rules : List Rule} {f v : Nat} {l : List Nat} {c : FCfg Q} {W : Word} {s : Nat}
    (h : jump F rules f v l c = some (W, s)) : Run δ s c.toCfg (top F (0 :: 0 :: 0 :: W.digits)) := by
  simp only [jump] at h
  split at h
  · rename_i h₁
    simp only [Bool.and_eq_true] at h₁
    split at h
    · cases h
    · rename_i S e₁
      split at h
      · cases h
      · rename_i V e₂
        have g := visits_run M e₁
        rw [digits_strip _ e₂, ← isTop_eq h₁.1] at g
        exact climb_sound M h₁.2 f l _ _ _ _ _ h g
  · cases h

theorem hop_sound {rules : List Rule} {f v v' : Nat} {l : List Nat} {c c' : FCfg Q}
    (h : hop F rules f v l v' c = some c') : Run δ 0 c.toCfg c'.toCfg := by
  simp only [hop] at h
  split at h
  · cases h
  · rename_i W s e₁
    split at h
    · cases h
    · rename_i S e₂
      injection h with h
      have g₁ := jump_sound M e₁
      have g₂ := visits_run M e₂
      rw [digits_pushL] at g₂
      have e : c'.toCfg = top F S.digits := by
        rw [← h]; simp only [FCfg.toCfg, top, app_nil, app_cons, app_cells]
      rw [e]
      exact (g₁.trans g₂).le (by omega)

/-- A run of `n` steps on the finite tape, then `far`. -/
theorem far_sound {rules : List Rule} {f v : Nat} {l : List Nat} {N n : Nat} {c : FCfg Q}
    (h : ((fsteps δ n c).map (far F rules f v l N)).getD false = true) : ∃ d, steps δ N c.toCfg = some d := by
  cases e : fsteps δ n c with
  | none => rw [e] at h; cases h
  | some c' =>
    rw [e] at h
    simp only [Option.map_some, Option.getD_some, far] at h
    split at h
    · cases h
    · rename_i W s e₁
      have g : steps δ n c.toCfg = some c'.toCfg := by rw [FCfg.steps_eq, e]; rfl
      exact ((Run.of g).trans (jump_sound M e₁)).prefix (by have := of_decide_eq_true h; omega)

/-- The same after a run to a finite tape `c₁` (found by `hop`, and then `n` steps). -/
theorem far_after {rules rules' : List Rule} {f v v' n m : Nat} {l l' : List Nat} {f' w : Nat} {N : Nat} {c : FCfg Q}
    (h : ((((fsteps δ n c).bind (hop F rules f v l v')).bind (fsteps δ m)).map (far F rules' f' w l' N)).getD false = true) :
    ∃ d, steps δ N c.toCfg = some d := by
  cases e : fsteps δ n c with
  | none => rw [e] at h; cases h
  | some c₁ =>
    rw [e] at h
    simp only [Option.bind_some] at h
    cases e₁ : hop F rules f v l v' c₁ with
    | none => rw [e₁] at h; cases h
    | some c₂ =>
      rw [e₁] at h
      simp only [Option.bind_some] at h
      obtain ⟨d, hd⟩ := far_sound M h
      have g : steps δ n c.toCfg = some c₁.toCfg := by rw [FCfg.steps_eq, e]; rfl
      obtain ⟨n', _, g'⟩ := (Run.of g).trans (hop_sound M e₁)
      exact Run.prefix (s := n' + N) ⟨n' + N, Nat.le_refl _, steps_seq δ g' hd⟩ (by omega)

end

end TM.DigitVisit
