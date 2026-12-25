import Machine

/-!
The trip rule of 1RB1RA_1LC0RE_1LE0LD_0LB1LB_1RA0LF_1LD---.

A *trip* starts with the head in state `E` on the leftmost cell of the tape and ends the next time that happens, further
left.  At those moments the tape is `0 11`, then runs of 1s of any length with `0100` between them, up to the place where
the trip turns round.  `toks [a₁, …, aₘ] R` is `0100 1^(a₁+2) 0100 1^(a₂+2) … 0100 1^(aₘ+2) R`; a block `(11110100)^n` is
`n` runs of four 1s, so `n` entries `2`, and a wall between two blocks is a few other entries.

* `right_pass`, `left_pass`: the head crosses any such list in both directions, whatever the entries are.
* `trip_wall`: at the wall `0100 1^6 0100 1 0100 1^k` the trip turns.  The list gets one more entry `2` on the left, loses its
  last entry, and the wall gets three more 1s: `[l, a] , 6, k` becomes `[2, l], a + 4, k + 3`.
* `phase`: so while the last entries are `2`, which means that a block stands in front of the wall, the wall stays as it is.
  A block of `m` words lasts for `m` trips that all take the same number of steps and all turn at the same distance from the
  left end.
* `block_ends`: with any other entry `a` in front, the wall becomes `0100 1^(a+4) 0100 1 0100 1^(k+3)`, a different one.
  This is the jump.
* `trip_merge`: at a run followed by `01 01 00` the trip also turns, and joins this run and the next into one.
-/

namespace H152108

open TM

/-- The list of runs `0100 1^(a+2)`. -/
def toks : List Nat → Tape → Tape
  | [], R => R
  | a :: l, R => app [false, true, false, false] (rep (a + 2) [true] (toks l R))

/-- The cells the right pass leaves on the left, without the last 1. -/
def lft : List Nat → Tape → Tape
  | [], L => L
  | a :: l, L => lft l (rep a [true] (app [false, true, true, true, false, true] L))

/-- The cells the left pass leaves on the right. -/
def rgt : List Nat → Tape → Tape
  | [], R => R
  | a :: l, R => app [true, false, true, false, false] (rep (a + 1) [true] (rgt l R))

/-- Steps of the right pass and of the left pass. -/
def costR : List Nat → Nat
  | [] => 0
  | a :: l => 18 + a + costR l

def costL : List Nat → Nat
  | [] => 0
  | a :: l => costL l + (18 + 11 * a)

theorem ones_right (n : Nat) (L R : Tape) :
    steps n ⟨L, rep n [true] R, .A⟩ = some ⟨rep n [true] L, R, .A⟩ := by
  have h := cross_r trans (s := 1) (q := St.A) (u := []) (w := [true]) (v := [true]) (fun _ _ => rfl) n L R
  exact steps_congr trans (Nat.mul_one n) h

/-- `B` moves left through a run of 1s, 11 steps a cell. -/
theorem ones_left : ∀ (n : Nat) (L R : Tape),
    steps (11 * n) ⟨rep n [true] L, app [true, false, true, false, false] R, .B⟩ =
      some ⟨L, app [true, false, true, false, false] (rep n [true] R), .B⟩
  | 0, _, _ => rfl
  | n + 1, L, R => by
    have h1 : steps 11 ⟨rep (n + 1) [true] L, app [true, false, true, false, false] R, .B⟩ =
        some ⟨rep n [true] L, app [true, false, true, false, false] (app [true] R), .B⟩ := rfl
    have h2 := ones_left n L (app [true] R)
    rw [rep_app_comm] at h2
    exact steps_congr trans (by omega) (steps_seq trans h1 h2)

theorem right_pass : ∀ (l : List Nat) (L R : Tape),
    steps (costR l) ⟨cons true L, toks l R, .A⟩ = some ⟨cons true (lft l L), R, .A⟩
  | [], _, _ => rfl
  | a :: l, L, R => by
    have h1 : steps 18 ⟨cons true L, toks (a :: l) R, .A⟩ =
        some ⟨cons true (app [false, true, true, true, false, true] L), rep a [true] (toks l R), .A⟩ := rfl
    have h2 := ones_right a (cons true (app [false, true, true, true, false, true] L)) (toks l R)
    have h3 : rep a [true] (cons true (app [false, true, true, true, false, true] L)) =
        cons true (rep a [true] (app [false, true, true, true, false, true] L)) := rep_app_comm a [true] _
    rw [h3] at h2
    exact steps_seq trans (steps_seq trans h1 h2) (right_pass l _ R)

theorem left_pass : ∀ (l : List Nat) (L R : Tape),
    steps (costL l) ⟨lft l L, app [true, false, true, false, false] R, .B⟩ =
      some ⟨L, app [true, false, true, false, false] (rgt l R), .B⟩
  | [], _, _ => rfl
  | a :: l, L, R => by
    have h1 := left_pass l (rep a [true] (app [false, true, true, true, false, true] L)) R
    have h2 := ones_left a (app [false, true, true, true, false, true] L) (rgt l R)
    have h3 : steps 18 ⟨app [false, true, true, true, false, true] L,
          app [true, false, true, false, false] (rep a [true] (rgt l R)), .B⟩ =
        some ⟨L, app [true, false, true, false, false] (app [true, false, true, false, false]
          (app [true] (rep a [true] (rgt l R)))), .B⟩ := rfl
    exact steps_congr trans (by simp only [costL]; omega) (steps_seq trans h1 (steps_seq trans h2 h3))

/-- The left pass moves the list by 5 cells and changes nothing else. -/
theorem rgt_eq : ∀ (l : List Nat) (S : Tape), rgt l (cons true S) = cons true (toks l S)
  | [], _ => rfl
  | a :: l, S => by
    rw [rgt, rgt_eq l S]
    have h : rep (a + 1) [true] (cons true (toks l S)) = rep (a + 2) [true] (toks l S) := rep_app_comm (a + 1) [true] _
    rw [h]; rfl

theorem toks_append : ∀ (l l' : List Nat) (R : Tape), toks (l ++ l') R = toks l (toks l' R)
  | [], _, _ => rfl
  | a :: l, l', R => by simp only [List.cons_append, toks, toks_append l l' R]

/-- A trip, for any turning place: if the head turns at `X` and leaves `11…` there, the list `l` in front of it comes back
unchanged, with a new run of four 1s on its left. -/
theorem trip_of_turn {t : Nat} {X S : Tape}
    (ht : ∀ L : Tape, steps t ⟨cons true L, X, .A⟩ = some ⟨L, app [true, false, true, false, false] (cons true S), .B⟩)
    (l : List Nat) :
    steps (38 + t + costR l + costL l) ⟨blank, app [false, true, true] (toks l X), .E⟩ =
      some ⟨blank, app [false, true, true] (toks (2 :: l) S), .E⟩ := by
  have h1 : steps 3 ⟨blank, app [false, true, true] (toks l X), .E⟩ =
      some ⟨cons true (app [true, true] blank), toks l X, .A⟩ := rfl
  have h2 := right_pass l (app [true, true] blank) X
  have h3 := ht (lft l (app [true, true] blank))
  have h4 := left_pass l (app [true, true] blank) (cons true S)
  rw [rgt_eq] at h4
  have h5 : steps 35 ⟨app [true, true] blank, app [true, false, true, false, false] (cons true (toks l S)), .B⟩ =
      some ⟨blank, app [false, true, true] (toks (2 :: l) S), .E⟩ := by
    have hb : ∀ T : Tape, steps 35 ⟨app [true, true] (app [false, false, false] blank),
        app [true, false, true, false, false] T, .B⟩ =
        some ⟨blank, app [false, true, true, false, true, false, false, true, true, true] T, .E⟩ := fun _ => rfl
    have hz : app [false, false, false] blank = blank := by
      funext n; match n with
      | 0 => rfl
      | 1 => rfl
      | 2 => rfl
      | n + 3 => rfl
    have := hb (cons true (toks l S))
    rw [hz] at this
    exact this
  exact steps_congr trans (by omega)
    (steps_seq trans h1 (steps_seq trans h2 (steps_seq trans h3 (steps_seq trans h4 h5))))

/-- The turning wall `0100 1^x 0100 1 0100 1^k`. -/
def wall (x k : Nat) (R : Tape) : Tape :=
  app [false, true, false, false] (rep x [true] (app [false, true, false, false, true, false, true, false, false]
    (rep k [true] R)))

theorem rep_ones_app (n : Nat) (R : Tape) : app [true, true, true] (rep n [true] R) = rep (n + 3) [true] R := rfl

set_option maxRecDepth 4000 in
/-- One trip that turns at the wall: `[l, a], 6, k` to `[2, l], a + 4, k + 3`. -/
theorem trip_wall (l : List Nat) (a k : Nat) (R : Tape) :
    steps (115 + costR (l ++ [a]) + costL (l ++ [a])) ⟨blank, app [false, true, true] (toks (l ++ [a]) (wall 6 k R)), .E⟩ =
      some ⟨blank, app [false, true, true] (toks (2 :: l) (wall (a + 4) (k + 3) R)), .E⟩ := by
  have ht : ∀ L : Tape, steps 77 ⟨cons true L, wall 6 k R, .A⟩ =
      some ⟨L, app [true, false, true, false, false] (cons true (app [true, true, false, true, false, false, true, false,
        true, false, false] (rep (k + 3) [true] R))), .B⟩ := fun _ => rfl
  have h := trip_of_turn ht (l ++ [a])
  have e : toks (2 :: (l ++ [a])) (app [true, true, false, true, false, false, true, false, true, false, false]
      (rep (k + 3) [true] R)) = toks (2 :: l) (wall (a + 4) (k + 3) R) := by
    rw [← List.cons_append, toks_append]
    have h2 : ∀ T : Tape, rep (a + 2) [true] (app [true, true] T) = rep (a + 4) [true] T := by
      intro T
      have := rep_add (a + 2) 2 [true] T
      exact this.symm
    have h3 := h2 (app [false, true, false, false, true, false, true, false, false] (rep (k + 3) [true] R))
    exact congrArg (fun T => toks (2 :: l) (app [false, true, false, false] T)) h3
  rw [e] at h
  exact h

/-- The number of steps of one trip over the list `l` to the wall. -/
def tripCost (l : List Nat) : Nat := 115 + costR l + costL l

theorem costR_append (l l' : List Nat) : costR (l ++ l') = costR l + costR l' := by
  induction l with
  | nil => simp [costR]
  | cons a l ih => simp only [List.cons_append, costR, ih]; omega

theorem costL_append (l l' : List Nat) : costL (l ++ l') = costL l + costL l' := by
  induction l with
  | nil => simp [costL]
  | cons a l ih => simp only [List.cons_append, costL, ih]; omega

/-- Moving a run from one end of the list to the other does not change the cost of a trip. -/
theorem tripCost_rotate (l : List Nat) (a : Nat) : tripCost (a :: l) = tripCost (l ++ [a]) := by
  simp only [tripCost, costR_append, costL_append, costR, costL]; omega

theorem replicate_comm (n a : Nat) : List.replicate n a ++ [a] = a :: List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, ih]

/-- **A steady phase.**  A block of `b + m` words stands in front of the wall, and `l` is whatever is left of it (any walls and
blocks).  After `m` trips, `m` words have gone from that block to the left end and the run behind the wall is `3 m` cells
longer.  All `m` trips take the same number of steps. -/
theorem phase (R : Tape) (b : Nat) : ∀ (m : Nat) (l : List Nat) (k : Nat),
    steps (m * tripCost (l ++ List.replicate (b + m) 2))
      ⟨blank, app [false, true, true] (toks (l ++ List.replicate (b + m) 2) (wall 6 k R)), .E⟩ =
      some ⟨blank, app [false, true, true] (toks (List.replicate m 2 ++ l ++ List.replicate b 2) (wall 6 (k + 3 * m) R)), .E⟩
  | 0, l, k => by rw [Nat.zero_mul]; rfl
  | m + 1, l, k => by
    have e1 : l ++ List.replicate (b + (m + 1)) 2 = (l ++ List.replicate (b + m) 2) ++ [2] := by
      rw [List.append_assoc, replicate_comm]; rfl
    have h1 := trip_wall (l ++ List.replicate (b + m) 2) 2 k R
    have h2 := phase R b m (2 :: l) (k + 3)
    have c : tripCost (2 :: l ++ List.replicate (b + m) 2) = tripCost ((l ++ List.replicate (b + m) 2) ++ [2]) :=
      tripCost_rotate _ 2
    rw [c] at h2
    have e2 : List.replicate m 2 ++ (2 :: l) ++ List.replicate b 2 = List.replicate (m + 1) 2 ++ l ++ List.replicate b 2 := by
      have : List.replicate m 2 ++ (2 :: l) = List.replicate (m + 1) 2 ++ l := by
        rw [List.append_cons, replicate_comm]; rfl
      rw [this]
    rw [e2, show k + 3 + 3 * m = k + 3 * (m + 1) by omega] at h2
    rw [e1]
    have ct : ∀ x, tripCost x = 115 + costR x + costL x := fun _ => rfl
    exact steps_congr trans (by rw [Nat.succ_mul, ← ct]; omega) (steps_seq trans h1 h2)

/-- **The end of a phase.**  Once the block is used up, the run in front of the wall is the last one of the next wall.  If it
does not have four 1s, the next trip changes the turning wall itself. -/
theorem block_ends (R : Tape) (m : Nat) (l : List Nat) (a k : Nat) :
    ∃ n, steps n ⟨blank, app [false, true, true] (toks (l ++ [a] ++ List.replicate m 2) (wall 6 k R)), .E⟩ =
      some ⟨blank, app [false, true, true] (toks (List.replicate (m + 1) 2 ++ l) (wall (a + 4) (k + 3 * m + 3) R)), .E⟩ := by
  have h1 := phase R 0 m (l ++ [a]) k
  have h2 := trip_wall (List.replicate m 2 ++ l) a (k + 3 * m) R
  rw [Nat.zero_add] at h1
  rw [List.replicate_zero, List.append_nil, ← List.append_assoc] at h1
  exact ⟨_, steps_seq trans h1 h2⟩

/-- A trip that turns at a run followed by `01 01 00`: the run of `a + 2` and the next run, of `k`, become one of
`a + k + 3`. -/
theorem trip_merge (l : List Nat) (a k : Nat) (R : Tape) :
    ∃ n, steps n ⟨blank, app [false, true, true] (toks (l ++ [a]) (app [false, true, false, true, false, false]
        (rep k [true] R))), .E⟩ =
      some ⟨blank, app [false, true, true] (toks (2 :: l ++ [a + 1 + k]) R), .E⟩ := by
  have ht : ∀ L : Tape, steps 23 ⟨cons true L, app [false, true, false, true, false, false] (rep k [true] R), .A⟩ =
      some ⟨L, app [true, false, true, false, false] (cons true (rep (k + 1) [true] R)), .B⟩ := fun _ => rfl
  have h := trip_of_turn ht (l ++ [a])
  refine ⟨_, h.trans ?_⟩
  have e : rep (a + 2) [true] (rep (k + 1) [true] R) = rep (a + 1 + k + 2) [true] R := by
    rw [← rep_add]; congr 1; omega
  rw [← List.cons_append, toks_append, toks_append]
  show some (Cfg.mk blank (app _ (toks (2 :: l) (app [false, true, false, false] (rep (a + 2) [true]
    (rep (k + 1) [true] R))))) St.E) = _
  rw [e]; rfl


/-! ### A steady phase of the run from blank tape -/

/-- `toks` as a list of cells. -/
def toksL : List Nat → List Bool → List Bool
  | [], w => w
  | a :: l, w => [false, true, false, false] ++ List.replicate (a + 2) true ++ toksL l w

theorem app_replicate (n : Nat) (S : Tape) : app (List.replicate n true) S = rep n [true] S := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, app_cons, ih]; rfl

theorem app_toksL (l : List Nat) (w : List Bool) (S : Tape) : app (toksL l w) S = toks l (app w S) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [toksL, toks, ← app_app, app_replicate, ih]

/-- The blocks and walls of the run from blank tape after 244,337 steps: 25 runs of four 1s, the wall `6, 2, 7`, 35 runs of
four 1s. -/
def list₀ : List Nat := List.replicate 25 2 ++ [4, 0, 5]

/-- What stands behind the turning wall during that phase. -/
def tail₀ : List Bool := [false, true, false, false, true, true, true, true, true, true, true, true]

theorem reach₀ : steps 244337 init =
    some ⟨blank, app [false, true, true] (toks (list₀ ++ List.replicate 35 2) (wall 6 3 (app tail₀ blank))), .E⟩ := by
  have h : fsteps 244337 (FCfg.blank .A) = some ⟨[], [false, true, true] ++ toksL (list₀ ++ List.replicate 35 2)
      ([false, true, false, false, true, true, true, true, true, true, false, true, false, false, true, false, true, false,
        false, true, true, true] ++ tail₀), .E⟩ := by native_decide
  have := blank_reaches trans h
  refine Eq.trans this ?_
  simp only [FCfg.toCfg, ← app_app, app_toksL]
  rfl

/-- 35 trips later that block is gone, the wall is unchanged and the run of 1s behind it has grown from 3 to 108. -/
theorem phase₀ : steps (244337 + 35 * tripCost (list₀ ++ List.replicate 35 2)) init =
    some ⟨blank, app [false, true, true] (toks (List.replicate 35 2 ++ list₀) (wall 6 108 (app tail₀ blank))), .E⟩ := by
  have h := phase (app tail₀ blank) 0 35 list₀ 3
  rw [Nat.zero_add, List.replicate_zero, List.append_nil] at h
  exact steps_seq trans reach₀ h

/-- Each of these trips takes 3,931 steps. -/
example : tripCost (list₀ ++ List.replicate 35 2) = 3931 := by decide

end H152108
