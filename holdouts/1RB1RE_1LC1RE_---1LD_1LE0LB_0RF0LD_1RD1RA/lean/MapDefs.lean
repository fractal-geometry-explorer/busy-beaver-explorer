import Machine
import TM.MapOrbit

/-!
# 1RB1RE_1LC1RE_---1LD_1LE0LB_0RF0LD_1RD1RA: the words of the phase map

Hand-written.  Tape order: a = 01, b = 0111, M = 0110101 (the sweep marker).  The part of the tape left of the head
is read from the head outward, so there every word appears reversed (`aL`, `bL`, `ML`), and every list of blocks or
groups on the left is listed **nearest the head first**.

* `blk [rk, ..., r0]`: the blocks a^r0 1 a^r1 1 ... 1 a^rk, left of the head (a^rk nearest).
* `lsegs [(pk, gk), ..., (p0, g0)]`: the groups P_p0 b^g0 ... P_pk b^gk left of the blocks, where the patch P_p is
  `blk (pre p)`: P1 = a^2 1 a^3, P2 = a^3 1 a^4 1 a^3, P3 = a^3 1 a^3 1 a^3, P0 empty.
* `rrest [y0, ..., yk]`: a^y0 110 a^y1 110 ... 110 a^yk, right of the head (tape order).
-/

set_option autoImplicit false

namespace H4905

open TM

def wrep : Nat → List Bool → List Bool → List Bool
  | 0, _, s => s
  | n + 1, w, s => w ++ wrep n w s

theorem app_append' (u v : List Bool) (X : Tape) : app (u ++ v) X = app u (app v X) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp only [List.cons_append, app, ih]

theorem app_wrep (n : Nat) (w s : List Bool) (X : Tape) : app (wrep n w s) X = rep n w (app s X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [wrep, app_append', ih]; rfl

def aL : List Bool := [true, false]
def bL : List Bool := [true, true, true, false]
def ML : List Bool := [true, false, true, false, true, true, false]

/-- Blocks a^r separated by single 1s, nearest the head first. -/
def blk : List Nat → List Bool
  | [] => []
  | [r] => wrep r aL []
  | r :: s :: t => wrep r aL (true :: blk (s :: t))

/-- What lies beyond the nearest block: 1 and the next block, and so on. -/
def leftT : List Nat → Tape → Tape
  | [], X => X
  | r :: rs, X => cons true (rep r [true, false] (leftT rs X))

theorem app_blk (rs : List Nat) : ∀ (x : Nat) (X : Tape), app (blk (x :: rs)) X = rep x [true, false] (leftT rs X) := by
  induction rs with
  | nil => intro x X; simp only [blk, app_wrep, aL, app_nil, leftT]
  | cons s t ih => intro x X; simp only [blk, app_wrep, aL, app_cons, leftT]; rw [ih]

theorem leftT_append (u : List Nat) : ∀ (v : List Nat) (X : Tape), leftT (u ++ v) X = leftT u (leftT v X) := by
  induction u with
  | nil => intro v X; rfl
  | cons r u ih => intro v X; simp only [List.cons_append, leftT, ih]

/-- Add `d` to the last entry. -/
def addLast (d : Nat) : List Nat → List Nat
  | [] => []
  | [z] => [z + d]
  | y :: z :: t => y :: addLast d (z :: t)

theorem addLast_ne (d : Nat) : ∀ (l : List Nat), l ≠ [] → addLast d l ≠ []
  | [], h => absurd rfl h
  | [_], _ => List.cons_ne_nil _ _
  | _ :: _ :: _, _ => List.cons_ne_nil _ _

theorem addLast_add (a b : Nat) : ∀ (l : List Nat), addLast a (addLast b l) = addLast (b + a) l
  | [] => rfl
  | [z] => by simp only [addLast, Nat.add_assoc]
  | y :: z :: t => by
    have ih := addLast_add a b (z :: t)
    obtain ⟨z', t', e⟩ : ∃ z' t', addLast b (z :: t) = z' :: t' := by
      cases t with
      | nil => exact ⟨_, _, rfl⟩
      | cons w u => exact ⟨_, _, rfl⟩
    simp only [addLast, e] at ih ⊢
    rw [← ih]

/-- A block a^q put right after the farthest block merges with it. -/
theorem leftT_rep (q : Nat) (Z : Tape) : ∀ (x : Nat) (rs : List Nat),
    rep x [true, false] (leftT rs (rep q [true, false] Z)) = app (blk (addLast q (x :: rs))) Z := by
  intro x rs
  induction rs generalizing x with
  | nil => simp only [leftT, addLast, app_blk, rep_rep]
  | cons s t ih =>
    simp only [leftT, ih]
    cases t with
    | nil => simp only [addLast, app_blk, leftT]
    | cons w u => simp only [addLast, app_blk, leftT]

def pre : Nat → List Nat
  | 1 => [3, 2]
  | 2 => [3, 4, 3]
  | 3 => [3, 3, 3]
  | _ => []

def pwL (p : Nat) : List Bool := blk (pre p)

theorem pwL0 : pwL 0 = [] := rfl
theorem pwL1 : pwL 1 = [true, false, true, false, true, false, true, true, false, true, false] := rfl
theorem pwL2 : pwL 2 = [true, false, true, false, true, false, true, true, false, true, false, true, false, true,
    false, true, true, false, true, false, true, false] := rfl
theorem pwL3 : pwL 3 = [true, false, true, false, true, false, true, true, false, true, false, true, false, true,
    true, false, true, false, true, false] := rfl

/-- The groups left of the blocks, nearest first: b^g then the patch. -/
def lsegs : List (Nat × Nat) → List Bool
  | [] => []
  | (p, g) :: rs => wrep g bL (pwL p ++ lsegs rs)

def rrest : List Nat → List Bool
  | [] => []
  | [y] => wrep y [false, true] []
  | y :: z :: t => wrep y [false, true] ([true, true, false] ++ rrest (z :: t))

/-- What follows the first block on the right: nothing, or 110 and the next blocks. -/
def rtail : List Nat → List Bool
  | [] => []
  | z :: t => [true, true, false] ++ rrest (z :: t)

theorem rtail_nil : rtail [] = [] := rfl
theorem rtail_cons (z : Nat) (t : List Nat) : rtail (z :: t) = [true, true, false] ++ rrest (z :: t) := rfl

theorem rrest_cons (y : Nat) (t : List Nat) : rrest (y :: t) = wrep y [false, true] (rtail t) := by
  cases t <;> rfl

-- rotation lemmas: push a literal deeper through a repeat
theorem rot01 (n : Nat) (X : Tape) : cons true (rep n [false, true] X) = rep n [true, false] (cons true X) :=
  rep_rotate n [true] [false, true] [true, false] rfl X
theorem rot10 (n : Nat) (X : Tape) : cons false (rep n [true, false] X) = rep n [false, true] (cons false X) :=
  rep_rotate n [false] [true, false] [false, true] rfl X
theorem rot0111 (n : Nat) (X : Tape) : cons true (rep n [false, true, true, true] X) = rep n [true, false, true, true] (cons true X) :=
  rep_rotate n [true] [false, true, true, true] [true, false, true, true] rfl X
theorem rot1011 (n : Nat) (X : Tape) : cons true (rep n [true, false, true, true] X) = rep n [true, true, false, true] (cons true X) :=
  rep_rotate n [true] [true, false, true, true] [true, true, false, true] rfl X
theorem rot1101 (n : Nat) (X : Tape) : cons true (rep n [true, true, false, true] X) = rep n [true, true, true, false] (cons true X) :=
  rep_rotate n [true] [true, true, false, true] [true, true, true, false] rfl X
theorem rot1110 (n : Nat) (X : Tape) : cons false (rep n [true, true, true, false] X) = rep n [false, true, true, true] (cons false X) :=
  rep_rotate n [false] [true, true, true, false] [false, true, true, true] rfl X
theorem rot0101 (n : Nat) (X : Tape) : cons true (rep n [false, true, false, true] X) = rep n [true, false, true, false] (cons true X) :=
  rep_rotate n [true] [false, true, false, true] [true, false, true, false] rfl X
theorem rot1010 (n : Nat) (X : Tape) : cons false (rep n [true, false, true, false] X) = rep n [false, true, false, true] (cons false X) :=
  rep_rotate n [false] [true, false, true, false] [false, true, false, true] rfl X

theorem rep2 (n : Nat) (w : List Bool) (X : Tape) : rep (2 * n) w X = rep n (w ++ w) X := rep_double n w X

end H4905
