import Rules

/-!
# The block machine of 1RB0LA_1RC1RA_1RD1RE_1LC---_0RB1LF_1RA0LE, proved against the Turing machine

`Tokens.lean` states the rules on blocks, gaps and chains, but its link to the machine was only a check by simulation.  Here the link is proved:
`next` makes one move on such a configuration and gives the number of steps, and `next_sound` says that the machine makes exactly these steps.

* Left of the head: an open block of `c` ones, then closed blocks `L`, single 0s between them (missing blocks are empty).
* Right of the head: chains `1 (0 1)^p` followed by `z` zeros; the last one has blank tape behind it.
* `isD`: the head is in D on the first of `g` zeros (`g = 0`: blank tape).  Otherwise it is in C on the first 1 of the first chain.
-/

namespace H124869

open TM

/-- What stands right of the head. -/
inductive G where
  | nil
  | last (p : Nat)
  | ch (p z : Nat) (r : G)
  deriving Repr, DecidableEq

structure X where
  isD : Bool
  L : List Nat
  c : Nat
  g : Nat
  R : G
  deriving Repr, DecidableEq

@[inline] def hd : List Nat → Nat
  | [] => 0
  | b :: _ => b

@[inline] def tl : List Nat → List Nat
  | [] => []
  | _ :: l => l

/-- A chain and `g - 1` zeros are put in front. -/
@[inline] def push (p g : Nat) (R : G) : Option G :=
  match g with
  | 0 => match R with
    | .nil => some (.last p)
    | _ => none
  | 1 => match R with
    | .nil => none
    | _ => some (.ch p 0 R)
  | 2 => match R with
    | .nil => none
    | .last q => some (.last (p + 1 + q))
    | .ch q z r => some (.ch (p + 1 + q) z r)
  | g + 3 => match R with
    | .nil => none
    | _ => some (.ch p (g + 2) R)

/-- One move and its steps.  `none`: a shape with a gap of the wrong parity, or a defect `11` followed by a lone 1 and a gap. -/
@[inline] def next (x : X) : Option (X × Nat) :=
  if x.isD then
    if x.c % 2 = 1 then
      match push (x.c / 2) x.g x.R with
      | some R => some (⟨false, x.L, 1, 0, R⟩, x.c + 5)
      | none => none
    else if x.c = 0 then none
    else match push (x.c / 2 - 1) x.g x.R with
      | some R => some (⟨true, tl (tl x.L), hd (tl x.L) + 3, hd x.L + 1, R⟩, x.c + 9 + hd x.L)
      | none => none
  else match x.R with
    | .nil => none
    | .last p => some (⟨true, (x.c + 1) :: x.L, 2 * p + 2, 0, .nil⟩, 2 * p + 4)
    | .ch p 0 r =>
      match p, r with
      | _, .nil => none
      | 0, .last q => if x.c % 2 = 1 then
          some (⟨true, tl (tl x.L), hd (tl x.L) + 3, hd x.L + 1, .last (x.c / 2 + q)⟩, x.c + 9 + hd x.L) else none
      | 0, .ch q z r => if x.c % 2 = 1 then
          some (⟨true, tl (tl x.L), hd (tl x.L) + 3, hd x.L + 1, .ch (x.c / 2 + q) z r⟩, x.c + 9 + hd x.L) else none
      | p + 1, .last 0 => some (⟨true, x.L, x.c + 4, 0, .nil⟩, 4 * p + 8)
      | p + 1, .last (q + 1) => some (⟨true, x.L, x.c + 4, 2 * p + 1, .last q⟩, 4 * p + 8)
      | _ + 1, .ch 0 _ _ => none
      | p + 1, .ch (q + 1) z r => some (⟨true, x.L, x.c + 4, 2 * p + 1, .ch q z r⟩, 4 * p + 8)
    | .ch _ 1 _ => none
    | .ch p 2 r => match r with
      | .nil => none
      | _ => some (⟨false, (x.c + 1) :: x.L, 2 * p + 1, 0, r⟩, 2 * p + 3)
    | .ch _ 3 _ => none
    | .ch p (z + 4) r => match r with
      | .nil => none
      | _ => some (⟨true, (x.c + 1) :: x.L, 2 * p + 2, z + 1, r⟩, 2 * p + 4)

/-! ## The tape -/

abbrev ones (n : Nat) (T : Tape) : Tape := rep n [true] T
abbrev zeros (n : Nat) (T : Tape) : Tape := rep n [false] T

/-- The closed blocks. -/
def LT : List Nat → Tape
  | [] => blank
  | b :: L => cons false (ones b (LT L))

/-- The right side. -/
def GT : G → Tape
  | .nil => blank
  | .last p => cons true (rep p [false, true] blank)
  | .ch p z r => cons true (rep p [false, true] (zeros z (GT r)))

def X.cfg (x : X) : Config :=
  if x.isD then ⟨ones x.c (LT x.L), zeros x.g (GT x.R), .D⟩ else ⟨ones x.c (LT x.L), GT x.R, .C⟩

theorem LT_hd (L : List Nat) : LT L = cons false (ones (hd L) (LT (tl L))) := by
  cases L with
  | nil => exact cons_false_blank.symm
  | cons b L => rfl

theorem zeros_blank (n : Nat) : zeros n blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => show cons false (zeros n blank) = blank; rw [ih, cons_false_blank]

theorem ones_two (n : Nat) (T : Tape) : rep n [true, true] T = ones (2 * n) T := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons true (rep n [true, true] T)) = _; rw [ih]; rfl

theorem rot (n : Nat) (T : Tape) : rep n [true, false] (cons true T) = cons true (rep n [false, true] T) := by
  induction n with
  | zero => rfl
  | succ n ih => show cons true (cons false (rep n [true, false] (cons true T))) = _; rw [ih]; rfl

theorem ones_succ (n : Nat) (T : Tape) : ones n (cons true T) = cons true (ones n T) := rep_app_comm n [true] T
theorem zeros_succ (n : Nat) (T : Tape) : zeros n (cons false T) = cons false (zeros n T) := rep_app_comm n [false] T

/-! ## Sweeps -/

/-- F and E go left over ones: F writes 0, E keeps the 1. -/
theorem back (j : Nat) (L T : Tape) :
    steps (2 * j) ⟨ones (2 * j) L, cons true T, .F⟩ = some ⟨L, cons true (rep j [true, false] T), .F⟩ := by
  have c0 : ∀ L R : Tape, steps 2 ⟨app [true, true] L, app [true] R, .F⟩ = some ⟨L, app [true] (app [true, false] R), .F⟩ := fun _ _ => rfl
  have h := cross_l trans c0 j L T
  rw [ones_two] at h
  exact steps_congr trans (by omega) h

/-- The sweep over an odd rest ends in D, two blocks further left. -/
theorem back_even (j : Nat) (L : List Nat) (Y : Tape) :
    steps (2 * j + hd L + 8) ⟨ones (2 * j + 1) (LT L), cons true Y, .F⟩
      = some ⟨ones (hd (tl L) + 3) (LT (tl (tl L))), zeros (hd L + 1) (rep j [true, false] Y), .D⟩ := by
  have h₁ := back j (cons true (LT L)) Y
  rw [ones_succ] at h₁
  generalize rep j [true, false] Y = Z at *
  rw [LT_hd L] at h₁ ⊢
  have h₂ : steps 3 ⟨cons true (cons false (ones (hd L) (LT (tl L)))), cons true Z, .F⟩
      = some ⟨ones (hd L + 1) (LT (tl L)), cons true (cons false Z), .A⟩ := rfl
  have h₃ := back_A_1_1 (hd L + 1) (LT (tl L)) (cons false Z)
  rw [LT_hd (tl L)] at h₁ h₂ h₃ ⊢
  have h₄ : ∀ W, steps 4 ⟨cons false (ones (hd (tl L)) (LT (tl (tl L)))), cons true (cons false W), .A⟩
      = some ⟨ones (hd (tl L) + 3) (LT (tl (tl L))), W, .D⟩ := fun _ => rfl
  have h₅ := h₄ (zeros (hd L) (cons false Z))
  have h₆ := steps_seq trans h₁ (steps_seq trans h₂ (steps_seq trans h₃ h₅))
  have e : zeros (hd L + 1) Z = zeros (hd L) (cons false Z) := (zeros_succ _ _).symm
  rw [e]
  exact steps_congr trans (by omega) h₆

/-- C on a chain of two or more ones: A arrives behind it. -/
theorem over (q : Nat) (L T : Tape) :
    steps (2 * q + 3) ⟨L, cons true (rep (q + 1) [false, true] T), .C⟩
      = some ⟨ones (2 * q + 1) (cons false (cons true L)), T, .A⟩ := by
  have h₁ : steps 2 ⟨L, cons true (rep (q + 1) [false, true] T), .C⟩
      = some ⟨cons false (cons true L), cons true (rep q [false, true] T), .B⟩ := rfl
  have h₂ := run_B_10 q (cons false (cons true L)) (cons true T)
  rw [rot, ones_two] at h₂
  have h₃ : steps 1 ⟨ones (2 * q) (cons false (cons true L)), cons true T, .B⟩
      = some ⟨ones (2 * q + 1) (cons false (cons true L)), T, .A⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h₁ (steps_seq trans h₂ h₃))

/-- C on any chain with two or more zeros behind it: C again after two of them. -/
theorem cross (p c z : Nat) (L : List Nat) (T : Tape) :
    steps (2 * p + 3) ⟨ones c (LT L), cons true (rep p [false, true] (zeros (z + 2) T)), .C⟩
      = some ⟨ones (2 * p + 1) (LT ((c + 1) :: L)), zeros z T, .C⟩ := by
  cases p with
  | zero => rfl
  | succ q =>
    have h := over q (ones c (LT L)) (zeros (z + 2) T)
    have h' : steps 2 ⟨ones (2 * q + 1) (cons false (cons true (ones c (LT L)))), zeros (z + 2) T, .A⟩
        = some ⟨ones (2 * q + 3) (cons false (cons true (ones c (LT L)))), zeros z T, .C⟩ := rfl
    exact steps_congr trans (by omega) (steps_seq trans h h')

/-- C on a chain of two or more ones that touches the next one. -/
theorem defect (q c : Nat) (L T : Tape) :
    steps (4 * q + 8) ⟨ones c L, cons true (rep (q + 1) [false, true] (cons true T)), .C⟩
      = some ⟨ones (c + 4) L, zeros (2 * q) T, .D⟩ := by
  have h₁ := over q (ones c L) (cons true T)
  have h₂ := back_A_1_1 (2 * q + 1) (cons false (cons true (ones c L))) T
  have h₃ : steps 4 ⟨cons false (cons true (ones c L)), cons true (zeros (2 * q + 1) T), .A⟩
      = some ⟨ones (c + 4) L, zeros (2 * q) T, .D⟩ := rfl
  exact steps_congr trans (by omega) (steps_seq trans h₁ (steps_seq trans h₂ h₃))

theorem push_GT {p g : Nat} {R R' : G} (h : push p g R = some R') :
    ∃ T, GT R' = rep p [true, false] (cons true T) ∧ zeros g (GT R) = cons false T := by
  have shift : ∀ q (T : Tape), cons true (rep (p + 1 + q) [false, true] T)
      = cons true (rep p [false, true] (cons false (cons true (rep q [false, true] T)))) := by
    intro q T
    rw [show p + 1 + q = p + (1 + q) by omega, rep_add, rep_add]; rfl
  unfold push at h
  split at h
  · split at h
    · cases h; exact ⟨blank, (rot p blank).symm, cons_false_blank.symm⟩
    · cases h
  · split at h
    · cases h
    · cases h; exact ⟨GT R, (rot p _).symm, rfl⟩
  · split at h
    · cases h
    · next q => cases h; exact ⟨cons false (GT (.last q)), by rw [rot]; exact shift q blank, rfl⟩
    · next q z r => cases h; exact ⟨cons false (GT (.ch q z r)), by rw [rot]; exact shift q _, rfl⟩
  · next g => split at h
              · cases h
              · cases h; exact ⟨zeros (g + 2) (GT R), (rot p _).symm, rfl⟩

/-- **One move of the block machine is what the Turing machine does**, with the exact number of steps. -/
theorem next_sound {x y : X} {t : Nat} (h : next x = some (y, t)) : steps t x.cfg = some y.cfg := by
  obtain ⟨d, L, c, g, R⟩ := x
  unfold next at h
  cases d with
  | true =>
    simp only [ite_true] at h
    split at h
    · next hc =>
      split at h
      · next R' hp =>
        cases h
        obtain ⟨T, e, e'⟩ := push_GT hp
        obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
        simp only [X.cfg, ite_true, ite_false, Bool.false_eq_true, e, e', show (2 * j + 1) / 2 = j by omega]
        have h₁ : steps 3 ⟨ones (2 * j + 1) (LT L), cons false T, .D⟩ = some ⟨ones (2 * j) (LT L), cons true (cons true T), .F⟩ := rfl
        have h₂ := back j (LT L) (cons true T)
        have h₃ : ∀ W, steps 3 ⟨LT L, cons true W, .F⟩ = some ⟨cons true (LT L), W, .C⟩ := by
          intro W; rw [LT_hd L]; rfl
        exact steps_congr trans (by omega) (steps_seq trans h₁ (steps_seq trans h₂ (h₃ _)))
      · cases h
    · next hc =>
      split at h
      · cases h
      · next h0 =>
        split at h
        · next R' hp =>
          cases h
          obtain ⟨T, e, e'⟩ := push_GT hp
          obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 2 := ⟨c / 2 - 1, by omega⟩
          simp only [X.cfg, ite_true, e, e', show (2 * j + 2) / 2 - 1 = j by omega]
          have h₁ : steps 3 ⟨ones (2 * j + 2) (LT L), cons false T, .D⟩ = some ⟨ones (2 * j + 1) (LT L), cons true (cons true T), .F⟩ := rfl
          exact steps_congr trans (by omega) (steps_seq trans h₁ (back_even j L (cons true T)))
        · cases h
  | false =>
    simp only [Bool.false_eq_true, ite_false] at h
    have lone : ∀ q T, c % 2 = 1 → steps (c + 9 + hd L) ⟨ones c (LT L), cons true (cons true (rep q [false, true] T)), .C⟩
        = some ⟨ones (hd (tl L) + 3) (LT (tl (tl L))), zeros (hd L + 1) (cons true (rep (c / 2 + q) [false, true] T)), .D⟩ := by
      intro q T hc
      obtain ⟨j, rfl⟩ : ∃ j, c = 2 * j + 1 := ⟨c / 2, by omega⟩
      have h₁ : steps 2 ⟨ones (2 * j + 1) (LT L), cons true (cons true (rep q [false, true] T)), .C⟩
          = some ⟨ones (2 * j + 1) (LT L), cons true (cons true (rep q [false, true] T)), .F⟩ := rfl
      have h₂ := back_even j L (cons true (rep q [false, true] T))
      rw [rot, ← rep_add] at h₂
      rw [show (2 * j + 1) / 2 = j by omega]
      exact steps_congr trans (by omega) (steps_seq trans h₁ h₂)
    split at h
    · cases h
    · next p =>
      cases h
      have h₁ := cross p c 0 L blank
      rw [zeros_blank] at h₁
      have h₂ : steps 1 ⟨ones (2 * p + 1) (LT ((c + 1) :: L)), blank, .C⟩ = some ⟨ones (2 * p + 2) (LT ((c + 1) :: L)), blank, .D⟩ := rfl
      exact steps_congr trans (by omega) (steps_seq trans h₁ h₂)
    · next p r =>
      split at h
      · cases h
      · next q => split at h
                  · next hc => cases h; exact lone q blank hc
                  · cases h
      · next q z r => split at h
                      · next hc => cases h; exact lone q (zeros z (GT r)) hc
                      · cases h
      · next p =>
        cases h
        have h₁ := defect p c (LT L) blank
        rw [zeros_blank] at h₁; exact h₁
      · next p q =>
        cases h
        have h₁ := defect p c (LT L) (rep (q + 1) [false, true] blank)
        have e : zeros (2 * p) (rep (q + 1) [false, true] blank) = zeros (2 * p + 1) (cons true (rep q [false, true] blank)) := zeros_succ _ _
        rw [e] at h₁; exact h₁
      · cases h
      · next p q z r =>
        cases h
        have h₁ := defect p c (LT L) (rep (q + 1) [false, true] (zeros z (GT r)))
        have e : zeros (2 * p) (rep (q + 1) [false, true] (zeros z (GT r))) = zeros (2 * p + 1) (cons true (rep q [false, true] (zeros z (GT r)))) := zeros_succ _ _
        rw [e] at h₁; exact h₁
    · cases h
    · next p r =>
      split at h
      · cases h
      · cases h; exact cross p c 0 L (GT r)
    · cases h
    · next p z r =>
      split at h
      · cases h
      · cases h
        have h₁ := cross p c (z + 2) L (GT r)
        have h₂ : steps 1 ⟨ones (2 * p + 1) (LT ((c + 1) :: L)), zeros (z + 2) (GT r), .C⟩
            = some ⟨ones (2 * p + 2) (LT ((c + 1) :: L)), zeros (z + 1) (GT r), .D⟩ := rfl
        exact steps_congr trans (by omega) (steps_seq trans h₁ h₂)

/-! ## The run -/

/-- `n` moves; the counter `t` adds up the steps.  Stops early (`false`) where `next` has no move. -/
def run : Nat → X → Nat → Bool × X × Nat
  | 0, x, t => (true, x, t)
  | n + 1, x, t => match next x with
    | none => (false, x, t)
    | some (y, s) => run n y (t + s)

theorem run_sound (n : Nat) : ∀ {x y : X} {t t' : Nat} {b : Bool}, run n x t = (b, y, t') →
    t ≤ t' ∧ steps (t' - t) x.cfg = some y.cfg := by
  induction n with
  | zero => intro x y t t' b h; simp only [run] at h; cases h; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
  | succ n ih =>
    intro x y t t' b h
    simp only [run] at h
    split at h
    · cases h; exact ⟨Nat.le_refl _, by rw [Nat.sub_self]; rfl⟩
    · next z s hz =>
      obtain ⟨h₁, h₂⟩ := ih h
      exact ⟨by omega, steps_congr trans (by omega) (steps_seq trans (next_sound hz) h₂)⟩

/-- Where the run from blank tape comes in after three steps. -/
def start : X := ⟨true, [], 3, 0, .nil⟩

theorem start_cfg : steps 3 init = some start.cfg := by
  show some _ = some _
  congr 1

end H124869
