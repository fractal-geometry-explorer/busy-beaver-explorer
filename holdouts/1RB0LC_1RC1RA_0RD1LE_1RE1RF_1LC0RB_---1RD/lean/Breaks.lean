import Machine

/-!
# 1RB0LC_1RC1RA_0RD1LE_1RE1RF_1LC0RB_---1RD: data that never interacts, and the breaks where it does

Every other cell of a stretch of tape holds a `1`; the cells between are free bits.  `prs xs T` is the stretch
`1 x₁ 1 x₂ …` read away from the head, `sfx xs T` the same read as `x₁ 1 x₂ 1 …`.

* `left_pass`, `right_pass`: the head crosses such a stretch for **every** bit word; the bits move two cells and are
  complemented.  A pass out and back leaves the stretch as it was.
* `right_end`, `right_trip`: at a right end with no break the head turns back, and two bits are added, whatever the word.
* `break_bounce`, `break_pass`: at a break (two adjacent free cells, tape `00`) the head coming from the right either
  turns back and moves the break, or goes through; for every length `j` of the run of bits it reads first.
* `break_right`, `break_right'`: the head coming from the left goes through a break when the second bit after it is `0`.
* `breaks_touch_halts`: if the next break sits right behind that run, the machine halts.
* `any_distance_halts`: at every distance some data makes two breaks meet, so distance alone never excludes a halt.

Kernel only.  Not covered: the other cases at a break, the left end (where breaks are born), and the question whether
two breaks of the run from blank tape ever touch.
-/

namespace H52486

open TM

/-- `1 x₁ 1 x₂ … T`. -/
def prs : List Bool → Tape → Tape
  | [], T => T
  | x :: xs, T => cons true (cons x (prs xs T))

/-- `x₁ 1 x₂ 1 … T`. -/
def sfx : List Bool → Tape → Tape
  | [], T => T
  | x :: xs, T => cons x (cons true (sfx xs T))

/-- The bits complemented and in reverse order: what a pass leaves on the other side of the head. -/
def flip (xs : List Bool) : List Bool := (xs.map (!·)).reverse

theorem prs_append (xs ys : List Bool) (T : Tape) : prs (xs ++ ys) T = prs xs (prs ys T) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [prs, ih]

theorem flip_cons (x : Bool) (xs : List Bool) : flip (x :: xs) = flip xs ++ [!x] := by simp [flip]

theorem flip_flip (xs : List Bool) : flip (flip xs) = xs := by
  simp [flip, List.map_reverse, Function.comp_def]

/-- Steps of one pass: 2 for a bit `0`, 6 for a bit `1`. -/
def cost : List Bool → Nat
  | [] => 0
  | false :: xs => 2 + cost xs
  | true :: xs => 6 + cost xs

/-- **Leftward pass**, for every bit word `xs`. -/
theorem left_pass (xs : List Bool) (L R : Tape) :
    steps (cost xs) ⟨prs xs L, cons false R, .E⟩ = some ⟨L, cons false (prs (flip xs) R), .E⟩ := by
  induction xs generalizing R with
  | nil => rfl
  | cons x xs ih =>
    rw [flip_cons, prs_append]
    cases x
    · exact steps_seq trans (a := 2) (c' := ⟨prs xs L, cons false (cons true (cons true R)), .E⟩) rfl (ih _)
    · exact steps_seq trans (a := 6) (c' := ⟨prs xs L, cons false (cons true (cons false R)), .E⟩) rfl (ih _)

/-- **Rightward pass**, for every bit word `xs`. -/
theorem right_pass (xs : List Bool) (L R : Tape) :
    steps (cost xs) ⟨cons true (cons true L), sfx xs R, .A⟩
      = some ⟨cons true (cons true (prs (flip xs) L)), R, .A⟩ := by
  induction xs generalizing L with
  | nil => rfl
  | cons x xs ih =>
    rw [flip_cons, prs_append]
    cases x
    · exact steps_seq trans (a := 2) (c' := ⟨cons true (cons true (cons true (cons true L))), sfx xs R, .A⟩) rfl (ih _)
    · exact steps_seq trans (a := 6) (c' := ⟨cons true (cons true (cons true (cons false L))), sfx xs R, .A⟩) rfl (ih _)

/-- **The free right end**: the head turns back; behind the last bit `x` the bits `0`, `1` appear. -/
theorem right_end (x : Bool) (L : Tape) :
    steps 18 ⟨cons true (cons true L), cons x blank, .A⟩ = some ⟨L, cons false (prs [x, false, true] blank), .E⟩ := by
  have h : ∀ T : Tape, steps 18 ⟨cons true (cons true L), cons x (app [false, false, false, false] T), .A⟩
      = some ⟨L, cons false (prs [x, false, true] T), .E⟩ := by
    intro T; cases x <;> rfl
  have hb := h blank
  simp only [app_cons, app_nil, cons_false_blank] at hb
  exact hb

/-- **Out to the right end and back**, for every word: the word is unchanged and two bits longer. -/
theorem right_trip (xs : List Bool) (x : Bool) (L : Tape) :
    ∃ n, steps n ⟨cons true (cons true L), sfx xs (cons x blank), .A⟩
      = some ⟨L, cons false (prs (xs ++ [x, false, true]) blank), .E⟩ := by
  have h := left_pass (flip xs) L (prs [x, false, true] blank)
  rw [flip_flip, ← prs_append] at h
  exact ⟨_, steps_seq trans (right_pass xs L _) (steps_seq trans (right_end x _) h)⟩

/-- `D` and `F` run right over pairs of 1s. -/
theorem d_run (n : Nat) (L R : Tape) :
    steps (n * 2) ⟨L, rep n [true, true] R, .D⟩ = some ⟨rep n [true, true] L, R, .D⟩ :=
  cross_r trans (s := 2) (q := .D) (u := []) (w := [true, true]) (v := [true, true]) (fun _ _ => rfl) n L R

theorem rep_ones (n : Nat) (T : Tape) : cons true (rep n [true, true] T) = rep n [true, true] (cons true T) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [rep_succ, app_cons, app_nil]; rw [← ih]

theorem prs_ones (n : Nat) (T : Tape) : prs (List.replicate n true) T = rep n [true, true] T := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, prs, ih]

/-- The first steps at a break: `D` runs right over the `1`s. -/
theorem break_enter (j : Nat) (L R : Tape) :
    steps (2 + (j + 1) * 2) ⟨cons false L, cons false (rep j [true, true] (cons true R)), .E⟩
      = some ⟨rep (j + 1) [true, true] (cons false L), R, .D⟩ := by
  refine steps_seq trans (c' := ⟨cons false L, rep (j + 1) [true, true] R, .D⟩) ?_ (d_run (j + 1) _ R)
  have : rep (j + 1) [true, true] R = cons true (rep j [true, true] (cons true R)) := by
    rw [← rep_ones]; rfl
  rw [this]; rfl

/-- **The break sends the head back** and moves right: `0|0 (11)^j 101010 1` becomes `0 (11)^j 111 00 111`. -/
theorem break_bounce (j : Nat) (L R : Tape) :
    steps (2 * j + 12) ⟨cons false L, cons false (rep j [true, true]
        (cons true (app [false, true, false, true, false, true] R))), .E⟩
      = some ⟨app [true, true, true, false, false, true, true, true] (rep j [true, true] (cons false L)), R, .A⟩ := by
  refine steps_congr trans (a := (2 + (j + 1) * 2) + 8) (by omega) (steps_seq trans (break_enter j L _) ?_)
  rfl

theorem prs_zeros (n : Nat) (T : Tape) : prs (List.replicate n false) T = rep n [true, false] T := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, prs, ih]

/-- **The break lets the head through**: `0|0 (11)^j 10 111` becomes `0 1110 (10)^j 10`, head on the left. -/
theorem break_pass (j : Nat) (L R : Tape) :
    ∃ n, steps n ⟨cons false L, cons false (rep j [true, true] (cons true (app [false, true, true, true] R))), .E⟩
      = some ⟨L, cons false (app [true, true, true, false] (rep j [true, false] (app [true, false] R))), .E⟩ := by
  have h1 : steps 5 ⟨rep (j + 1) [true, true] (cons false L), app [false, true, true, true] R, .D⟩
      = some ⟨cons true (rep (j + 1) [true, true] (cons false L)), cons false (cons true (cons false R)), .E⟩ := rfl
  have h2 := left_pass (List.replicate (j + 1) true ++ [false]) L (cons true (cons false R))
  have e1 : prs (List.replicate (j + 1) true ++ [false]) L = cons true (rep (j + 1) [true, true] (cons false L)) := by
    rw [prs_append, prs_ones, rep_ones]; rfl
  have e2 : flip (List.replicate (j + 1) true ++ [false]) = true :: List.replicate (j + 1) false := by
    simp [flip]
  rw [e1, e2] at h2
  refine ⟨_, steps_seq trans (break_enter j L _) (steps_seq trans h1 (h2.trans ?_))⟩
  simp only [prs, prs_zeros]
  rfl

/-- **Two breaks that touch halt the machine**: the run of `1`s behind the break ends at another break. -/
theorem breaks_touch_halts (j : Nat) (L R : Tape) :
    Halts trans ⟨cons false L, cons false (rep j [true, true] (cons false R)), .E⟩ := by
  refine ⟨2 + (j * 2 + 1), ⟨cons true (rep j [true, true] (cons false L)), cons false R, .F⟩, ?_, rfl⟩
  refine steps_seq trans (c' := ⟨cons false L, rep j [true, true] (cons true (cons false R)), .D⟩) ?_
    (steps_seq trans (d_run j _ _) rfl)
  rw [← rep_ones]; rfl

/-- From the left through a break, second bit after it `0`, last bit before it `0`. -/
theorem break_right (L R : Tape) :
    steps 7 ⟨cons true (cons true L), app [false, false, true, false, true] R, .A⟩
      = some ⟨app [true, true, true, false, true, true, true] L, R, .A⟩ := rfl

/-- The same with last bit before it `1`. -/
theorem break_right' (L R : Tape) :
    steps 11 ⟨cons true (cons true L), app [true, false, true, false, true] R, .A⟩
      = some ⟨app [true, true, true, false, true, true, false] L, R, .A⟩ := rfl

/-- `1 (1011)^k = (1101)^k 1`. -/
theorem rep_rot4' (k : Nat) (T : Tape) : cons true (rep k [true, false, true, true] T)
    = rep k [true, true, false, true] (cons true T) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [rep_succ, app_cons, app_nil]; rw [← ih]

/-- **Two breaks at any distance can meet.**  Tape `L 0 11 (1101)^k 11011 0101111111 01`, head on the blank to its right in
state `E`.  It has two breaks, with the free bits `(10)^k` between them, up to a bounded number of bits.  For every `k`
and every `L` the machine halts, after `162 + 20 k` steps: the left break crosses the whole stretch in one visit.
So no distance between two breaks is safe for all data. -/
theorem any_distance_halts (k : Nat) (L : Tape) :
    ∃ c, steps (162 + 20 * k)
        ⟨app [true, false, true, true, true, true, true, true, true, false, true, false, true, true, false, true, true]
          (rep k [true, false, true, true] (app [true, true, false] L)), blank, .E⟩ = some c ∧ step c = none := by
  have hb : blank = app [false, false, false, false, false, false] blank := by
    simp only [app_cons, app_nil, cons_false_blank]
  -- the data to the right of the stretch once the head enters it
  let T : Tape := app [true, false, true, true, true, false, true, false, true, true, false, true, false, true, false,
    true, true, false, false, false, false, false] blank
  have h1 : ∀ X : Tape, steps 53 ⟨app [true, false, true, true, true, true, true, true, true, false, true, false,
      true, true, false, true, true] X, app [false, false, false, false, false, false] blank, .E⟩
      = some ⟨X, app [false] T, .E⟩ := fun _ => rfl
  have h2 := cross_l trans (s := 8) (q := .E) (u := [false]) (w := [true, false, true, true])
    (v := [true, false, true, true]) (fun _ _ => rfl) k (app [true, true, false] L) T
  have h3 : ∀ Y : Tape, steps 4 ⟨app [true, true, false] L, app [false] Y, .E⟩
      = some ⟨app [true, false, false] L, cons true Y, .A⟩ := fun _ => rfl
  have h4 := cross_r trans (s := 12) (q := .A) (u := [true, false, false]) (w := [true, true, false, true])
    (v := [true, true, true, false]) (fun _ _ => rfl) k L (cons true T)
  have h5 : ∀ X : Tape, ∃ c, steps 105 ⟨app [true, false, false] X, cons true T, .A⟩ = some c
      ∧ step c = none := fun _ => ⟨_, rfl, rfl⟩
  rw [← rep_rot4'] at h4
  obtain ⟨c, h5, hc⟩ := h5 (rep k [true, true, true, false] L)
  refine ⟨c, ?_, hc⟩
  rw [hb]
  exact steps_congr trans (by omega) (steps_seq trans (h1 _) (steps_seq trans h2 (steps_seq trans (h3 _)
    (steps_seq trans h4 h5))))

end H52486
