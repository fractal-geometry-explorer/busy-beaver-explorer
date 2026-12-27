import Machine

/-!
# The gaps between the ones, and one pass over them

Whenever the head reaches a new cell at the left end in state A with the first one two cells away, the tape is a row of single ones
separated by gaps of zeros.  `g z` is the half tape with the gaps `z` (nearest first) and `rec z` is such a visit.
Between two visits the head makes one *pass*: it goes right through the gaps, turns, and comes back in one of two ways
(`false`: S, `true`: F).

`P n z k z'` lists the rules of a pass, gap by gap; `n` is a lower bound for its steps (one for every gap 3 that it crosses).
`rec_pass`: a pass of kind S leads from `rec z` to `rec (3 :: z')`, one of kind F to `rec (1 :: 1 :: z')`.
The list is complete: the one case without a rule is a gap 1 followed by a gap 0, and there the machine halts.
-/

set_option autoImplicit false

namespace H104106

open TM

/-- `s` zeros in front of `t`. -/
def zer : Nat → Tape → Tape
  | 0, t => t
  | s + 1, t => cons false (zer s t)

/-- The half tape with the gaps `z`, nearest first; each gap ends with a one. -/
def g : List Nat → Tape
  | [] => blank
  | s :: z => zer s (cons true (g z))

/-- What the head leaves behind on its way in: `true` for a gap 3, `false` for a gap 0. -/
def T : List Bool → Tape
  | [] => app [false, true, true] blank
  | true :: m => app [false, true, true, true] (T m)
  | false :: m => app [true] (T m)

/-- The head enters the half tape `L`. -/
def In (L : Tape) (m : List Bool) : Config := ⟨T m, L, .D⟩

/-- The head comes back and leaves the half tape `L`. -/
def Out : Bool → Tape → List Bool → Config
  | false, L, m => ⟨fun n => T m (n + 1), cons (T m 0) (app [false, false] L), .A⟩
  | true, L, m => ⟨fun n => T m (n + 1), cons (T m 0) (app [false] L), .B⟩

/-- One pass over the gaps, in at least `n` steps. -/
inductive P : Nat → List Nat → Bool → List Nat → Prop
  | three {n : Nat} {z z' : List Nat} {k : Bool} : P n z k z' → P (n + 1) (3 :: z) k (3 :: z')
  | zeroS {n s : Nat} {z z' : List Nat} : P n z false (s :: z') → P n (0 :: z) true ((s + 2) :: z')
  | zeroS_nil {n : Nat} {z : List Nat} : P n z false [] → P n (0 :: z) true []
  | zeroF {n : Nat} {z z' : List Nat} : P n z true z' → P n (0 :: z) false z'
  | nil : P 0 [] false [1]
  | big (s : Nat) (z : List Nat) : P 0 ((s + 4) :: z) false (1 :: s :: z)
  | one_nil : P 0 [1] false [0]
  | one (s : Nat) (z : List Nat) : P 0 (1 :: (s + 1) :: z) false (0 :: s :: z)
  | two_nil : P 0 [2] false []
  | two (s : Nat) (z : List Nat) : P 0 (2 :: s :: z) false ((s + 1) :: z)
  | weak {n m : Nat} {z z' : List Nat} {k : Bool} : P n z k z' → m ≤ n → P m z k z'

/-- The machine goes from `c` to `d` in at least `n` steps. -/
def Run (n : Nat) (c d : Config) : Prop := ∃ k, n ≤ k ∧ steps k c = some d

theorem Run.refl (c : Config) : Run 0 c c := ⟨0, Nat.le_refl _, rfl⟩

theorem Run.trans {n m : Nat} {a b c : Config} (h : Run n a b) (k : Run m b c) : Run (n + m) a c := by
  obtain ⟨i, hi, h⟩ := h
  obtain ⟨j, hj, k⟩ := k
  exact ⟨i + j, by omega, steps_seq H104106.trans h k⟩

theorem Run.weaken {n m : Nat} {a b : Config} (h : Run n a b) (hm : m ≤ n) : Run m a b := by
  obtain ⟨i, hi, h⟩ := h
  exact ⟨i, by omega, h⟩

/-- A pass inside a pass: way in, the pass over the rest, way out. -/
theorem Run.nest {i j n : Nat} {a b c d : Config} (h : steps i a = some b) (r : Run n b c) (k : steps j c = some d) :
    Run (i + n) a d :=
  ((Run.trans ⟨i, Nat.le_refl _, h⟩ r).trans ⟨j, Nat.zero_le _, k⟩)

theorem run_pass {n : Nat} {z z' : List Nat} {k : Bool} (h : P n z k z') : ∀ m, Run n (In (g z) m) (Out k (g z') m) := by
  induction h with
  | @three n z z' k _ ih =>
    intro m
    cases k with
    | false => exact (Run.nest (i := 4) (j := 8) rfl (ih (true :: m)) rfl).weaken (by omega)
    | true => exact (Run.nest (i := 4) (j := 6) rfl (ih (true :: m)) rfl).weaken (by omega)
  | @zeroS n s z z' _ ih =>
    intro m
    have h : steps 1 (In (g (0 :: z)) m) = some (In (g z) (false :: m)) := rfl
    exact (Run.nest (i := 1) (j := 1) (n := n) h (ih (false :: m)) rfl).weaken (Nat.le_add_left _ _)
  | @zeroS_nil n z _ ih =>
    intro m
    have h : steps 1 (In (g (0 :: z)) m) = some (In (g z) (false :: m)) := rfl
    have e : cons false blank = blank := cons_false_blank
    have o : steps 1 (⟨fun n => T (false :: m) (n + 1), cons true blank, .A⟩ : Config) = some (Out true (g []) m) := rfl
    have p := ih (false :: m)
    rw [show Out false (g []) (false :: m) = ⟨fun n => T (false :: m) (n + 1), cons true (cons false (cons false blank)), .A⟩ from rfl, e, e] at p
    exact (Run.nest h p o).weaken (Nat.le_add_left _ _)
  | @zeroF n z z' _ ih =>
    intro m
    have h : steps 1 (In (g (0 :: z)) m) = some (In (g z) (false :: m)) := rfl
    exact (Run.nest (i := 1) (j := 1) (n := n) h (ih (false :: m)) rfl).weaken (Nat.le_add_left _ _)
  | nil => intro m; exact ⟨7, Nat.zero_le _, rfl⟩
  | big s z => intro m; exact ⟨7, Nat.zero_le _, rfl⟩
  | one_nil => intro m; exact ⟨5, Nat.zero_le _, rfl⟩
  | one s z => intro m; exact ⟨5, Nat.zero_le _, rfl⟩
  | two_nil =>
    intro m
    refine ⟨5, Nat.zero_le _, ?_⟩
    have e : cons false blank = blank := cons_false_blank
    show some (Out false (cons false blank) m) = _
    rw [e]; rfl
  | two s z => intro m; exact ⟨5, Nat.zero_le _, rfl⟩
  | weak _ hm ih => intro m; exact (ih m).weaken hm

/-- A visit to the left end with the gaps `z` behind the first one. -/
def rec (z : List Nat) : Config := ⟨blank, cons false (cons false (cons true (g z))), .A⟩

/-- **One pass of the machine.** -/
theorem rec_pass {n : Nat} {z z' : List Nat} {k : Bool} (h : P n z k z') :
    Run (n + 1) (rec z) (rec (if k then 1 :: 1 :: z' else 3 :: z')) := by
  have i : steps 3 (rec z) = some (In (g z) []) := rfl
  cases k with
  | false =>
    have o : steps 10 (Out false (g z') []) = some (rec (3 :: z')) := rfl
    exact (Run.nest i (run_pass h []) o).weaken (by omega)
  | true =>
    have o : steps 13 (Out true (g z') []) = some (rec (1 :: 1 :: z')) := rfl
    exact (Run.nest i (run_pass h []) o).weaken (by omega)

end H104106
