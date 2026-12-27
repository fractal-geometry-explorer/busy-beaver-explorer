import ListRules
import TM.MapOrbit

/-!
# 1RB0LF_1LC1RA_0RD1LB_0LA0RE_1RC1RB_---0LD: the map on lists

At the moments the map looks at, the left of the tape is a list of numbers, each number x a block `0 (001)^x`, and the
right is `(000001)^k`, then separators S or T each followed by a run of `000001`, then the tail a or b, then blank tape.
The state is C, on the second cell of the right part.  The two numbers nearest the head are J and N.
Every theorem below is one line of the map, for all numbers and lists.  (In `py/list_map.py` the numbers p, n, j are one
smaller: x = p + 1.)
-/

namespace H69875

open TM

def u : List Bool := [true, false, false]
def g : List Bool := [false, false, false, false, false, true]

/-- The left of the tape for a list of numbers, nearest first: each x is a block `0 (001)^x`. -/
def lst : List Nat → Tape
  | [] => blank
  | x :: xs => rep x u (cons false (lst xs))

/-- Separator S (`false`) or T (`true`). -/
def sepW : Bool → List Bool
  | false => [false, false, true, true, false, false, false, false, false, true]
  | true => [false, false, true, true, true, true, true, false, false, true, false, false, true, false, false, true,
      false, false, true]

/-- Tail a (`false`) or b (`true`). -/
def tailW : Bool → List Bool
  | false => [false, false, true]
  | true => [false, false, true, true, true, true, true, false, false, true, false, false, true]

def rest : List (Bool × Nat) → Bool → Tape
  | [], b => app (tailW b) blank
  | (s, q) :: r, b => app (sepW s) (rep q g (rest r b))

def right (k : Nat) (r : List (Bool × Nat)) (b : Bool) : Tape := rep k g (rest r b)

/-- The configuration of the state (xs; k, r, b): C reads the second cell of the right part. -/
def cfg (xs : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) : Config := ⟨lst xs, tail (right k r b), .C⟩

theorem right_eq (k : Nat) (r : List (Bool × Nat)) (b : Bool) : right k r b = cons false (tail (right k r b)) := by
  cases k with
  | succ k => rfl
  | zero =>
    cases r with
    | nil => cases b <;> rfl
    | cons p r => obtain ⟨s, q⟩ := p; cases s <;> rfl

theorem rot (n : Nat) (X : Tape) :
    cons true (rep n [false, false, true] (cons false (cons false X))) = rep (n + 1) u X := by
  have h := rep_rotate n [true] [false, false, true] u rfl (cons false (cons false X))
  exact h.trans (rep_app_comm n u X)

theorem dbl (n : Nat) (X : Tape) : rep n [true, false, false, true, false, false] X = rep (2 * n) u X :=
  (rep_double n u X).symm

theorem lst_zero : lst [0] = lst [] := cons_false_blank

abbrev Pl : Config → Config → Prop := Plus trans

theorem steps_eq {n : Nat} {c c' d d' : Config} (h : steps n c = some d) (e₁ : c' = c) (e₂ : d = d') :
    steps n c' = some d' := by rw [e₁, h, e₂]

/-! ## The lines of the map -/

theorem countSteps (J N : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    steps (10 * J + 32) (cfg ((J + 1) :: (N + 1) :: l) (k + 1) r b) = some (cfg ((J + 4) :: N :: l) k r b) := by
  refine steps_eq (lCount J (rep N u (cons false (lst l))) (tail (right k r b))) ?_ ?_
  · refine cfg_eq rfl ?_
    show cons false (cons false (cons false (cons false (cons true (right k r b))))) = _
    rw [right_eq k r b]; rfl
  · refine cfg_eq ?_ rfl
    show app (u ++ u) (cons true (rep J [false, false, true] (cons false (cons false (app u (cons false
      (rep N u (cons false (lst l)))))))))  = _
    rw [rot, rep_app_comm]; rfl

theorem count (J N : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (cfg ((J + 1) :: (N + 1) :: l) (k + 1) r b) (cfg ((J + 4) :: N :: l) k r b) :=
  plus_of (countSteps J N l k r b) rfl rfl

theorem pushS (J : Nat) (l : List Nat) (q : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (cfg ((J + 1) :: l) 0 ((false, q) :: r) b) (cfg (3 :: (J + 1) :: l) q r b) := by
  refine plus_of (lPushS (cons false (cons false (rep J u (cons false (lst l))))) (tail (right q r b))) ?_ rfl
  refine cfg_eq rfl ?_
  show app [false, true, true, false, false, false, false, false, true] (right q r b) = _
  rw [right_eq q r b]; rfl

theorem pushT (J : Nat) (l : List Nat) (q : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (cfg ((J + 1) :: l) 0 ((true, q) :: r) b) (cfg (6 :: (J + 1) :: l) q r b) := by
  refine plus_of (lPushT (cons false (cons false (rep J u (cons false (lst l))))) (tail (right q r b))) ?_ rfl
  refine cfg_eq rfl ?_
  show app [false, true, true, true, true, true, false, false, true, false, false, true, false, false, true, false,
    false, true] (right q r b) = _
  rw [right_eq q r b]; rfl

/-- The configuration half way through a pop: the new right part is written, the number P below N = 0 is next. -/
def mid (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) : Config :=
  ⟨rep 1 u (cons false (lst l)), cons true (cons true (right k r b)), .A⟩

theorem popS (i : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (cfg ((2 * i + 1) :: 0 :: l) (k + 3) r b) (mid l (i + 1) ((false, k) :: r) b) := by
  refine plus_of (lPopS i (lst l) (tail (right k r b))) ?_ ?_
  · refine cfg_eq ?_ ?_
    · show rep (2 * i + 1) u (cons false (cons false (lst l))) = app u (rep i _ _)
      rw [dbl]; rfl
    · show app [false, false, false, false, true] (app g (app g (right k r b))) = _
      rw [right_eq k r b]; rfl
  · refine cfg_eq rfl ?_
    show _ = cons true (cons true (rep (i + 1) g (app (sepW false) (right k r b))))
    rw [← rep_app_comm, right_eq k r b]; rfl

theorem popT (i : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (cfg ((2 * i + 2) :: 0 :: l) (k + 3) r b) (mid l i ((true, k) :: r) b) := by
  refine plus_of (lPopT i (lst l) (tail (right k r b))) ?_ ?_
  · refine cfg_eq ?_ ?_
    · show rep (2 * i + 2) u (cons false (cons false (lst l))) = app u (app u (rep i _ _))
      rw [dbl]; rfl
    · show app [false, false, false, false, true] (app g (app g (right k r b))) = _
      rw [right_eq k r b]; rfl
  · refine cfg_eq rfl ?_
    show _ = cons true (cons true (rep i g (app (sepW true) (right k r b))))
    rw [right_eq k r b]; rfl

theorem mid_pop (P : Nat) (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (mid ((P + 1) :: l) k r b) (cfg (3 :: P :: l) k r b) := by
  refine plus_of (lPopZ (rep P u (cons false (lst l))) (tail (right k r b))) ?_ rfl
  refine cfg_eq rfl ?_
  rw [← right_eq]

theorem mid_refill (l : List Nat) (k : Nat) (r : List (Bool × Nat)) (b : Bool) :
    Pl (mid (0 :: l) (k + 2) r b) (cfg (6 :: 0 :: l) k r b) := by
  refine plus_of (lRefZ (lst l) (tail (right k r b))) ?_ rfl
  refine cfg_eq rfl ?_
  show cons true (cons true (app g (app g (right k r b)))) = _
  rw [right_eq k r b]; rfl

/-- An empty list on the left acts as a 0. -/
theorem mid_nil (k : Nat) (r : List (Bool × Nat)) (b : Bool) : mid [] k r b = mid [0] k r b := by
  unfold mid; rw [lst_zero]

/-! ## The right end -/

/-- D has passed the right end: `J` units, then `0 D>` on blank tape. -/
def fin (J : Nat) (l : List Nat) : Config := ⟨cons false (rep J u (cons false (lst l))), blank, .D⟩

theorem tail_a (J : Nat) (l : List Nat) : Pl (cfg ((J + 1) :: l) 0 [] false) (fin (J + 2) l) :=
  plus_of (lTailA (cons false (cons false (rep J u (cons false (lst l)))))) rfl rfl

theorem tail_b (J : Nat) (l : List Nat) : Pl (cfg ((J + 1) :: l) 0 [] true) (fin 4 ((J + 1) :: l)) :=
  plus_of (lTailB (cons false (cons false (rep J u (cons false (lst l)))))) rfl rfl

theorem fin_bounce (J N : Nat) (l : List Nat) : Pl (fin (J + 1) ((N + 1) :: l)) (fin (J + 3) (N :: l)) := by
  refine plus_of (lBounce J (rep N u (cons false (lst l)))) (cfg_eq rfl cons_false_blank.symm) ?_
  refine cfg_eq ?_ rfl
  show cons false (app u (cons true (rep J [false, false, true] (cons false (cons false (app u (cons false
      (rep N u (cons false (lst l)))))))))) = _
  rw [rot, rep_app_comm]; rfl

/-- All bounces of a phase. -/
theorem fin_bounces (N : Nat) : ∀ (J : Nat) (l : List Nat), Star trans (fin (J + 1) (N :: l)) (fin (J + 1 + 2 * N) (0 :: l)) := by
  induction N with
  | zero => intro J l; exact Star.refl _
  | succ N ih =>
    intro J l
    have h := ih (J + 2) l
    rw [show J + 2 + 1 + 2 * N = J + 1 + 2 * (N + 1) by omega] at h
    exact ((fin_bounce J N l).trans_star h).star

theorem fin_odd (i : Nat) (l : List Nat) : Pl (fin (2 * i + 3) (0 :: l)) (mid l i [] true) := by
  refine plus_of (lEndOdd i (lst l)) (cfg_eq ?_ cons_false_blank.symm) rfl
  show cons false (rep (2 * i + 3) u (cons false (cons false (lst l)))) = cons false (app u (app u (app u (rep i _ _))))
  rw [dbl]; rfl

theorem fin_even (i : Nat) (l : List Nat) : Pl (fin (2 * i + 2) (0 :: l)) (mid l (i + 1) [] false) := by
  refine plus_of (lEndEven i (lst l)) (cfg_eq ?_ cons_false_blank.symm) ?_
  · show cons false (rep (2 * i + 2) u (cons false (cons false (lst l)))) = cons false (app u (app u (rep i _ _)))
    rw [dbl]; rfl
  · refine cfg_eq rfl ?_
    show _ = cons true (cons true (rep (i + 1) g (app (tailW false) blank)))
    rw [← rep_app_comm]; rfl

theorem one_odd (i : Nat) (l : List Nat) : Pl (cfg ((2 * i + 1) :: 0 :: l) 1 [] false) (mid l i [] true) := by
  refine plus_of (lOneOdd i (lst l)) (cfg_eq ?_ rfl) rfl
  show rep (2 * i + 1) u (cons false (cons false (lst l))) = app u (rep i _ _)
  rw [dbl]; rfl

theorem one_even (i : Nat) (l : List Nat) : Pl (cfg ((2 * i + 2) :: 0 :: l) 1 [] false) (mid l (i + 2) [] false) := by
  refine plus_of (lOneEven i (lst l)) (cfg_eq ?_ rfl) ?_
  · show rep (2 * i + 2) u (cons false (cons false (lst l))) = app u (app u (rep i _ _))
    rw [dbl]; rfl
  · refine cfg_eq rfl ?_
    show _ = cons true (cons true (rep (i + 2) g (app (tailW false) blank)))
    rw [← rep_app_comm, ← rep_app_comm]; rfl

end H69875
