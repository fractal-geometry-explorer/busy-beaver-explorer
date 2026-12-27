import TM.Multiplier

/-!
# Two odometers whose digits multiply: a word read in units of three cells

For the machines of `TM.Multiplier`.  Between two moments at which the stack is empty the head reads a long word and
rebuilds the stack.  Two parts of such a round follow a simple rule for every length.

* `front`: `(1010)^m 100` pushes `m` digits `z` and a `d` and visits nothing.
* `Unit3`: the units `000`, `100`, `110`, `010`.  **Each pushes one `d`, after 1, 0, 2 or 3 visits** (`read_unit`).
* `units_or`: a word of units is read to its end, or **the stack is emptied on a word that begins `100`, `000` or `110`
  and never on the `111` a halt needs**.
* `blank_or`: from any stack on blank tape the machine runs forever or empties the stack on such a word.
* `goes`, `goes_sound`: runs the rules until none fits, to exhibit stacks from which the machine does halt.
-/

namespace TM.Multiplier

variable {Q : Type} {δ : Q → Bool → Option (Bool × Dir × Q)} {B C : Q}

open Tok

/-! ## The front of a word -/

/-- `m` digits `z` on top. -/
def zsT : Nat → Tape → Tape
  | 0, l => l
  | m + 1, l => put z (zsT m l)

/-- `(1010)^m` in front of a word. -/
def tens : Nat → Tape → Tape
  | 0, w => w
  | m + 1, w => app [true, false, true, false] (tens m w)

theorem zsT_put : ∀ (m : Nat) (l : Tape), zsT m (put z l) = put z (zsT m l)
  | 0, _ => rfl
  | m + 1, l => by simp only [zsT, zsT_put m l]

theorem read_tens (R : Rules δ B C) (w : Tape) : ∀ (m : Nat) (l : Tape),
    steps δ (4 * m) (rd B l (tens m w)) = some (rd B (zsT m l) w)
  | 0, _ => rfl
  | m + 1, l => by
    have h := steps_seq δ (R.r1010 l (tens m w)) (read_tens R w m (put z l))
    rw [zsT_put] at h
    exact steps_congr δ (by omega) h

/-- **The front**: `(1010)^m 100`, which is `(10)^(2m+1) 0`, pushes `m` digits 0 and a `d` without a visit. -/
theorem front (R : Rules δ B C) (m : Nat) (l w : Tape) :
    steps δ (4 * m + 7) (rd B l (tens m (app [true, false, false] w))) = some (rd B (put d (zsT m l)) w) :=
  steps_seq δ (read_tens R _ m l) (R.r100 (zsT m l) w)

/-! ## Units of three cells -/

inductive Unit3 where
  | u000 | u100 | u110 | u010
  deriving DecidableEq, Repr

namespace Unit3

def cells : Unit3 → List Bool
  | u000 => [false, false, false]
  | u100 => [true, false, false]
  | u110 => [true, true, false]
  | u010 => [false, true, false]

/-- The visits a unit makes. -/
def visits : Unit3 → Nat
  | u000 => 1
  | u100 => 0
  | u110 => 2
  | u010 => 3

/-- Its own steps, without those of the visits. -/
def cost : Unit3 → Nat
  | u000 => 12
  | u100 => 7
  | u110 => 19
  | u010 => 24

end Unit3

open Unit3

theorem read_000 (R : Rules δ B C) {l l' : Tape} {c : Nat} (h : Visit δ B C l l' c) (w : Tape) :
    steps δ (12 + c) (rd B l (app [false, false, false] w)) = some (rd B (put d l') w) :=
  steps_congr δ (by omega) (steps_seq δ (R.r0 l (app [false, false] w))
    (steps_seq δ (h (app [true, false, false] w)) (R.r100 l' w)))

theorem read_110 (R : Rules δ B C) {l l₁ l₂ : Tape} {a b : Nat} (h₁ : Visit δ B C l l₁ a) (h₂ : Visit δ B C l₁ l₂ b)
    (w : Tape) : steps δ (19 + (a + b)) (rd B l (app [true, true, false] w)) = some (rd B (put d l₂) w) :=
  steps_congr δ (by omega) (steps_seq δ (R.r11 l (app [false] w))
    (steps_seq δ (h₁ (app [false, false, false] w)) (read_000 R h₂ w)))

/-- **Each unit pushes one `d`** on what its visits leave. -/
theorem read_unit (R : Rules δ B C) (u : Unit3) {l l' : Tape} {c : Nat} (h : Vn δ B C u.visits l l' c) (w : Tape) :
    steps δ (u.cost + c) (rd B l (app u.cells w)) = some (rd B (put d l') w) := by
  cases u with
  | u000 => exact read_000 R (Vn.one.1 h) w
  | u100 => cases h; exact R.r100 l w
  | u110 =>
    cases h with
    | succ v t => exact read_110 R v (Vn.one.1 t) w
  | u010 =>
    cases h with
    | succ v t =>
      cases t with
      | succ v' t =>
        have t := Vn.one.1 t
        exact steps_congr δ (by simp only [cost]; omega) (steps_seq δ (R.r0 l (app [true, false] w))
          (steps_seq δ (v (app [true, true, false] w)) (read_110 R v' t w)))

/-- The stack is emptied (or the visit never ends): the head starts a visit that does not come back, with one of
`100`, `000`, `110` behind the `10` that marks a visit. -/
def Lost (δ : Q → Bool → Option (Bool × Dir × Q)) (B C : Q) (x : Cfg Q) : Prop :=
  ∃ n l v, steps δ n x = some (vt C l (app [true, false] v)) ∧ (¬ ∃ l' c, Visit δ B C l l' c) ∧
    ∃ w, v = app [true, false, false] w ∨ v = app [false, false, false] w ∨ v = app [true, true, false] w

/-- A visit that is lost there is not one on `0 1 1`, the only kind that can lead to a halt: that one has `111`. -/
theorem lost_not_111 {v w : Tape} (h : v = app [true, false, false] w ∨ v = app [false, false, false] w ∨
    v = app [true, true, false] w) : ¬ ∃ w', v = app [true, true, true] w' := by
  rintro ⟨w', e⟩
  rcases h with h | h | h <;> rw [h] at e
  · exact absurd (congrFun e 1) (by simp [app, cons])
  · exact absurd (congrFun e 0) (by simp [app, cons])
  · exact absurd (congrFun e 2) (by simp [app, cons])

theorem Lost.after {x y : Cfg Q} {n : Nat} (h : steps δ n x = some y) (H : Lost δ B C y) : Lost δ B C x := by
  obtain ⟨m, l, v, hm, r⟩ := H
  exact ⟨n + m, l, v, steps_seq δ h hm, r⟩

theorem or_000 (R : Rules δ B C) (l w : Tape) :
    (∃ n l', steps δ (n + 1) (rd B l (app [false, false, false] w)) = some (rd B (put d l') w)) ∨
      Lost δ B C (rd B l (app [false, false, false] w)) := by
  by_cases h : ∃ l' c, Visit δ B C l l' c
  · obtain ⟨l', c, h⟩ := h
    exact .inl ⟨11 + c, l', steps_congr δ (by omega) (read_000 R h w)⟩
  · exact .inr ⟨5, l, _, R.r0 l (app [false, false] w), h, w, .inl rfl⟩

theorem or_110 (R : Rules δ B C) (l w : Tape) :
    (∃ n l', steps δ (n + 1) (rd B l (app [true, true, false] w)) = some (rd B (put d l') w)) ∨
      Lost δ B C (rd B l (app [true, true, false] w)) := by
  by_cases h : ∃ l' c, Visit δ B C l l' c
  · obtain ⟨l₁, c, h⟩ := h
    have e := steps_seq δ (R.r11 l (app [false] w)) (h (app [false, false, false] w))
    rcases or_000 (B := B) (C := C) R l₁ w with ⟨n, l', t⟩ | t
    · exact .inl ⟨7 + c + n, l', steps_congr δ (by omega) (steps_seq δ e t)⟩
    · exact .inr (t.after e)
  · exact .inr ⟨7, l, _, R.r11 l (app [false] w), h, w, .inr (.inl rfl)⟩

theorem unit_or (R : Rules δ B C) (u : Unit3) (l w : Tape) :
    (∃ n l', steps δ (n + 1) (rd B l (app u.cells w)) = some (rd B (put d l') w)) ∨
      Lost δ B C (rd B l (app u.cells w)) := by
  cases u with
  | u000 => exact or_000 R l w
  | u100 => exact .inl ⟨6, l, R.r100 l w⟩
  | u110 => exact or_110 R l w
  | u010 =>
    by_cases h : ∃ l' c, Visit δ B C l l' c
    · obtain ⟨l₁, c, h⟩ := h
      have e := steps_seq δ (R.r0 l (app [true, false] w)) (h (app [true, true, false] w))
      rcases or_110 (B := B) (C := C) R l₁ w with ⟨n, l', t⟩ | t
      · exact .inl ⟨5 + c + n, l', steps_congr δ (by omega) (steps_seq δ e t)⟩
      · exact .inr (t.after e)
    · exact .inr ⟨5, l, _, R.r0 l (app [true, false] w), h, w, .inr (.inr rfl)⟩

/-- The units in front of a word. -/
def units : List Unit3 → Tape → Tape
  | [], w => w
  | u :: us, w => app u.cells (units us w)

/-- **A word of units** is read to its end, or the stack is lost on a word that cannot lead to a halt there. -/
theorem units_or (R : Rules δ B C) (w : Tape) : ∀ (us : List Unit3) (l : Tape),
    (∃ n l', us.length ≤ n ∧ steps δ n (rd B l (units us w)) = some (rd B l' w)) ∨ Lost δ B C (rd B l (units us w))
  | [], l => .inl ⟨0, l, Nat.le_refl _, rfl⟩
  | u :: us, l => by
    rcases unit_or (B := B) (C := C) R u l (units us w) with ⟨n, l₁, h⟩ | h
    · rcases units_or R w us (put d l₁) with ⟨m, l₂, hm, h'⟩ | h'
      · exact .inl ⟨n + 1 + m, l₂, by simp only [List.length_cons]; omega, steps_seq δ h h'⟩
      · exact .inr (h'.after h)
    · exact .inr h

theorem units_blank : ∀ n : Nat, units (List.replicate n u000) blank = blank
  | 0 => rfl
  | n + 1 => by
    show app [false, false, false] (units (List.replicate n u000) blank) = blank
    rw [units_blank n]
    simp only [app_cons, app_nil, cons_false_blank]

/-- **On blank tape**, from any stack: the machine never halts, or the stack is lost on a word that cannot lead to a
halt there. -/
theorem blank_or (R : Rules δ B C) (us : List Unit3) (l : Tape) :
    ¬ Halts δ (rd B l (units us blank)) ∨ Lost δ B C (rd B l (units us blank)) := by
  by_cases h : Lost δ B C (rd B l (units us blank))
  · exact .inr h
  · refine .inl (not_halts_of_forall δ fun n => ?_)
    rcases units_or (B := B) (C := C) R blank us l with ⟨a, l₁, _, h₁⟩ | h'
    · rcases units_or (B := B) (C := C) R blank (List.replicate n u000) l₁ with ⟨b, l₂, hb, h₂⟩ | h'
      · rw [units_blank] at h₂
        rw [List.length_replicate] at hb
        obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (show n ≤ a + b by omega)
        exact steps_le δ (he ▸ steps_seq δ h₁ h₂)
      · rw [units_blank] at h'
        exact absurd (h'.after h₁) h
    · exact absurd h' h

/-! ## Stacks from which the machine halts -/

/-- Follows the rules until none fits; `none` if the fuel runs out first. -/
def goes (tw : Bool) (f : Nat) : Nat → State → Nat → Option (State × Nat)
  | 0, _, _ => none
  | g + 1, s, n =>
    match next tw f ⟨s.mode, s.stack, pad s.word⟩ with
    | none => some (s, n)
    | some (s', c) => goes tw f g s' (n + c)

theorem goes_sound (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) {f : Nat} {x : Cfg Q} :
    ∀ (g : Nat) {s t : State} {n m : Nat}, steps δ n x = some (s.cfg B C D) → goes tw f g s n = some (t, m) →
      steps δ m x = some (t.cfg B C D)
  | 0, _, _, _, _, _, h => by cases h
  | g + 1, s, t, n, m, hs, h => by
    simp only [goes] at h
    split at h
    · cases h; exact hs
    · next s' c e =>
      have p : (⟨s.mode, s.stack, pad s.word⟩ : State).cfg B C D = s.cfg B C D := by
        simp only [State.cfg, app_pad]
      have e := next_sound R T e
      rw [p] at e
      exact goes_sound R T g (steps_seq δ hs e) h

/-- Does the run stop `k` steps after the last rule? -/
def stops (δ : Q → Bool → Option (Bool × Dir × Q)) (B C D : Q) (k : Nat) : Option (State × Nat) → Bool
  | none => false
  | some (t, _) =>
    match steps δ k (t.cfg B C D) with
    | none => false
    | some c => (step δ c).isNone

/-- **If the rules lead from a state to one that stops, the machine halts from there.** -/
theorem halts_of_goes (R : Rules δ B C) {D : Q} {tw : Bool} (T : Twin δ B D tw) {f g k : Nat} {s : State}
    (h : stops δ B C D k (goes tw f g s 0) = true) : Halts δ (s.cfg B C D) := by
  unfold stops at h
  split at h
  · cases h
  next t m e =>
  split at h
  · cases h
  next c hc =>
  exact ⟨m + k, c, steps_seq δ (goes_sound R T g rfl e) hc, by simpa using h⟩

end TM.Multiplier
