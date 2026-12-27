import Machine

/-!
# The gaps between the ones, and one pass over them

Whenever the head reaches a new cell at the right end in state B, the tape is a row of single ones separated by gaps of zeros.
`g z` is the half tape with the gaps `z` (nearest first), and `rec z` is such a visit: a gap 3 (the head stands on it) and then `z`.
Between two visits the head makes one *pass*: it goes left through the gaps, turns, and comes back in one of two ways (`false`: S, `true`: F).

`P z k z'` lists the rules of a pass, gap by gap: a 3 stays, a 5 falls apart into `1, 1, 1`, and so on.
`rec_pass`: a pass of kind S leads from `rec z` to `rec (3 :: z')`, one of kind F to `rec (1 :: 1 :: 1 :: z')`.

The rules here are those that the four runs of this table use.  `py/gappass.py` has the complete list; the machine halts where a rule would shorten a gap 0, as in `4, 0` or `0, 0, 0`.
-/

set_option autoImplicit false

namespace H49413

open TM

/-- `s` zeros in front of `t`. -/
def zer : Nat → Tape → Tape
  | 0, t => t
  | s + 1, t => cons false (zer s t)

/-- The half tape with the gaps `z`, nearest first; each gap ends with a one. -/
def g : List Nat → Tape
  | [] => blank
  | s :: z => zer s (cons true (g z))

/-- What the head leaves behind on its way in, by the gaps it crossed. -/
inductive Blk where
  | three | five | swap | twoThree | twoOne

/-- The cells right of the head on the way in are `1, 1, 1` and then this. -/
def T : List Blk → Tape
  | [] => app [true, true, true] blank
  | .three :: m => app [false, true, true, true] (T m)
  | .five :: m => app [true, true, true, true, true, true] (T m)
  | .swap :: m => app [true, true, true] (T m)
  | .twoThree :: m => app [false, false, true, false, true, true, true] (T m)
  | .twoOne :: m => app [false, true, false, true, true, true] (T m)

/-- The head enters the half tape `L`. -/
def In (L : Tape) (m : List Blk) : Config := ⟨fun n => L (n + 1), cons (L 0) (app [true, true, true] (T m)), .F⟩

/-- The head comes back and leaves the half tape `L`. -/
def Out : Bool → Tape → List Blk → Config
  | false, L, m => ⟨L, app [true, true, true] (T m), .C⟩
  | true, L, m => ⟨app [true, false, true] L, app [false, true, true] (T m), .B⟩

/-- One pass over the gaps. -/
inductive P : List Nat → Bool → List Nat → Prop
  | three {z z' : List Nat} {k : Bool} : P z k z' → P (3 :: z) k (3 :: z')
  | five {z z' : List Nat} {k : Bool} : P z k z' → P (5 :: z) k (1 :: 1 :: 1 :: z')
  | four {s : Nat} {z z' : List Nat} {k : Bool} : P (s :: z) k z' → P (4 :: (s + 1) :: z) k (1 :: 1 :: 1 :: z')
  | swapS {z z' : List Nat} : P z false z' → P (0 :: 1 :: z) true z'
  | swapF {z z' : List Nat} : P z true z' → P (0 :: 1 :: z) false (1 :: 1 :: 1 :: z')
  | zerosS {s : Nat} {z z' : List Nat} : P (s :: z) false z' → P (0 :: 0 :: (s + 1) :: z) true z'
  | zerosF {s : Nat} {z z' : List Nat} : P (s :: z) true z' → P (0 :: 0 :: (s + 1) :: z) false (1 :: 1 :: 1 :: z')
  | twoThreeS {z z' : List Nat} : P z false z' → P (2 :: 3 :: z) false (3 :: 0 :: 1 :: z')
  | twoThreeF {z z' : List Nat} : P z true z' → P (2 :: 3 :: z) false (5 :: 3 :: z')
  | twoOne {z z' : List Nat} {k : Bool} : P z k z' → P (2 :: 0 :: 1 :: z) k (5 :: z')
  | nil : P [] true [1, 0]
  | one_nil : P [1] false []
  | one (s : Nat) (z : List Nat) : P (1 :: s :: z) false ((s + 2) :: z)
  | big (s : Nat) (z : List Nat) : P ((s + 6) :: z) true (1 :: 0 :: s :: z)
  | zero_nil : P [0] false [1, 0]
  | zero (s : Nat) (z : List Nat) : P (0 :: (s + 2) :: z) false (1 :: 0 :: s :: z)
  | two_nil : P [2] false [5, 1, 0]
  | two (z : List Nat) : P (2 :: 1 :: z) false (3 :: 0 :: z)
  | two_zero : P [2, 0] true [3, 0]
  | two_two : P [2, 2] false [3, 0, 3, 1, 0]
  | four_nil : P [4] true [1, 1, 1, 1, 0]

/-- The machine goes from `c` to `d` in at least `n` steps. -/
def Run (n : Nat) (c d : Config) : Prop := ∃ k, n ≤ k ∧ steps k c = some d

theorem Run.trans {n m : Nat} {a b c : Config} (h : Run n a b) (k : Run m b c) : Run (n + m) a c := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, k⟩ := k
  exact ⟨i + j, by omega, steps_seq H49413.trans h k⟩

theorem Run.weaken {n m : Nat} {a b : Config} (h : Run n a b) (hm : m ≤ n) : Run m a b := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by omega, h⟩

/-- A pass inside a pass: way in, the pass over the rest, way out. -/
theorem Run.nest {i j n : Nat} {a b c d : Config} (h : steps i a = some b) (r : Run n b c) (k : steps j c = some d) (hi : 1 ≤ i) :
    Run (n + 1) a d :=
  ((Run.trans ⟨i, hi, h⟩ r).trans ⟨j, Nat.zero_le _, k⟩).weaken (by omega)

/-- The number of gaps 3 in front. -/
def lead : List Nat → Nat
  | 3 :: z => lead z + 1
  | _ => 0

theorem run_pass {z z' : List Nat} {k : Bool} (h : P z k z') : ∀ m, Run (lead z) (In (g z) m) (Out k (g z') m) := by
  induction h with
  | @three z z' k _ ih =>
    intro m
    cases k with
    | false => exact .nest (i := 4) (j := 6) rfl (ih (.three :: m)) rfl (by decide)
    | true => exact .nest (i := 4) (j := 18) rfl (ih (.three :: m)) rfl (by decide)
  | @five z z' k _ ih =>
    intro m
    cases k with
    | false => exact (Run.nest (i := 16) (j := 12) rfl (ih (.five :: m)) rfl (by decide)).weaken (Nat.zero_le _)
    | true => exact (Run.nest (i := 16) (j := 12) rfl (ih (.five :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | @four s z z' k _ ih =>
    intro m
    cases k with
    | false => exact (Run.nest (i := 18) (j := 12) rfl (ih (.five :: m)) rfl (by decide)).weaken (Nat.zero_le _)
    | true => exact (Run.nest (i := 18) (j := 12) rfl (ih (.five :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | swapS _ ih => intro m; exact (Run.nest (i := 5) (j := 7) rfl (ih (.swap :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | swapF _ ih => intro m; exact (Run.nest (i := 5) (j := 5) rfl (ih (.swap :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | zerosS _ ih => intro m; exact (Run.nest (i := 7) (j := 7) rfl (ih (.swap :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | zerosF _ ih => intro m; exact (Run.nest (i := 7) (j := 5) rfl (ih (.swap :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | twoThreeS _ ih => intro m; exact (Run.nest (i := 7) (j := 15) rfl (ih (.twoThree :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | twoThreeF _ ih => intro m; exact (Run.nest (i := 7) (j := 19) rfl (ih (.twoThree :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | @twoOne z z' k _ ih =>
    intro m
    cases k with
    | false => exact (Run.nest (i := 8) (j := 8) rfl (ih (.twoOne :: m)) rfl (by decide)).weaken (Nat.zero_le _)
    | true => exact (Run.nest (i := 8) (j := 32) rfl (ih (.twoOne :: m)) rfl (by decide)).weaken (Nat.zero_le _)
  | nil => intro m; exact ⟨27, Nat.zero_le _, rfl⟩
  | one_nil =>
    intro m
    refine ⟨3, Nat.zero_le _, ?_⟩
    have e : cons false (cons false blank) = blank := by rw [cons_false_blank, cons_false_blank]
    show some (Out false (cons false (cons false blank)) m) = _
    rw [e]; rfl
  | one s z => intro m; exact ⟨3, Nat.zero_le _, rfl⟩
  | big s z => intro m; exact ⟨27, Nat.zero_le _, rfl⟩
  | zero_nil => intro m; exact ⟨9, Nat.zero_le _, rfl⟩
  | zero s z => intro m; exact ⟨9, Nat.zero_le _, rfl⟩
  | two_nil => intro m; exact ⟨31, Nat.zero_le _, rfl⟩
  | two z => intro m; exact ⟨15, Nat.zero_le _, rfl⟩
  | two_zero => intro m; exact ⟨45, Nat.zero_le _, rfl⟩
  | two_two => intro m; exact ⟨43, Nat.zero_le _, rfl⟩
  | four_nil => intro m; exact ⟨57, Nat.zero_le _, rfl⟩

/-- A visit to the right end with the gaps `z` behind the first gap 3. -/
def rec (z : List Nat) : Config := ⟨cons false (cons false (cons true (g z))), blank, .B⟩

/-- **One pass of the machine.** -/
theorem rec_pass {z z' : List Nat} {k : Bool} (h : P z k z') :
    Run (lead z + 1) (rec z) (rec (if k then 1 :: 1 :: 1 :: z' else 3 :: z')) := by
  have i : steps 16 (rec z) = some (In (g z) []) := rfl
  cases k with
  | false =>
    have o : steps 23 (Out false (g z') []) = some (rec (3 :: z')) := rfl
    exact .nest i (run_pass h []) o (by decide)
  | true =>
    have o : steps 10 (Out true (g z') []) = some (rec (1 :: 1 :: 1 :: z')) := rfl
    exact .nest i (run_pass h []) o (by decide)

end H49413
