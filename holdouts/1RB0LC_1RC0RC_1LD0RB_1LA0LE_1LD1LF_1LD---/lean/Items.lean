import Counter
import Pieces2

/-!
# Items, and the chains of pieces that make up a special sweep

The abstract configuration of `py/abs/absm.py`: a list of *items*, most significant first, then the blocks
`(10)^a 0 0 0 (10)^b` and the head (state B) on the blank cell to the right.  The items are the words

* `d1 u v = (10)^u (01)^v` and `d0 u v = (10)^u 0 0 (01)^v` (TM10's digits, `It.d true u v` and `It.d false u v`),
* `M = 0 0 1`, `Y n = (10)^n 1` and `I = 1`.

A sweep starts at the right end (`chunkA`), E walks left over the digits it passes (`lpassS`, `lpass0`), turns at
the first item it cannot pass (the *blocker*), and the head walks back to the right end, either in state C (a carry:
`cpass` for each passed digit, then `cend`) or in state B (an overflow: `bpass`, then `bend`).  This file proves the
three chains (left, B, C) for every list of passed digits, and how their output reads as items.
-/

namespace H83065

open TM

/-! ## Items -/

inductive It where
  | d (k : Bool) (u v : Nat)
  | M
  | Y (n : Nat)
  | I
  deriving DecidableEq, Repr

/-- Push an item onto a left stream (the stream reads the item from right to left). -/
def iw : It → Tape → Tape
  | .d true u v, X => rep v [true, false] (rep u [false, true] X)
  | .d false u v, X => rep v [true, false] (cons false (cons false (rep u [false, true] X)))
  | .M, X => cons true (cons false (cons false X))
  | .Y n, X => cons true (rep n [false, true] X)
  | .I, X => cons true X

/-- A list of items, most significant first, pushed onto `X`. -/
def enc : List It → Tape → Tape
  | [], X => X
  | x :: xs, X => enc xs (iw x X)

theorem enc_append (xs ys : List It) (X : Tape) : enc (xs ++ ys) X = enc ys (enc xs X) := by
  induction xs generalizing X with
  | nil => rfl
  | cons x xs ih => simp [enc, ih]

theorem enc_snoc (xs : List It) (x : It) (X : Tape) : enc (xs ++ [x]) X = iw x (enc xs X) := by
  rw [enc_append]; rfl

/-- The configuration with items `its` and blocks `a`, `b`. -/
def Kc (its : List It) (a b : Nat) : Config :=
  ⟨rep b [false, true] (cons false (cons false (cons false (rep a [false, true] (enc its blank))))), blank, .B⟩

/-- An item without its last cell, which is a 1 (`none` if the item does not end in 1). -/
def iwm : It → Option (Tape → Tape)
  | .d true u (v + 1) => some fun X => rep v [false, true] (cons false (rep u [false, true] X))
  | .d false u (v + 1) => some fun X => rep v [false, true] (cons false (cons false (cons false (rep u [false, true] X))))
  | .M => some fun X => cons false (cons false X)
  | .Y n => some fun X => rep n [false, true] X
  | .I => some fun X => X
  | _ => none

/-- The item ends in 1. -/
def ends1 (x : It) : Prop := (iwm x).isSome

theorem rot1 (n : Nat) (X : Tape) : rep (n + 1) [true, false] X = cons true (rep n [false, true] (cons false X)) := by
  rw [← rot true false n X]

theorem iw_ends1 (x : It) (f : Tape → Tape) (h : iwm x = some f) (X : Tape) : iw x X = cons true (f X) := by
  match x, h with
  | .d true u (v + 1), h => simp [iwm] at h; subst h; simp only [iw]; rw [rot1]
  | .d false u (v + 1), h => simp [iwm] at h; subst h; simp only [iw]; rw [rot1]
  | .M, h => simp [iwm] at h; subst h; rfl
  | .Y n, h => simp [iwm] at h; subst h; rfl
  | .I, h => simp [iwm] at h; subst h; rfl

/-! ## The left chain -/

/-- A passed digit: `(x, y)` stands for `d1 (x + 2) (y + 1)`. -/
def pd (o : Nat × Nat) : It := .d true (o.1 + 2) (o.2 + 1)

/-- What E leaves to its right when it passes the digit `pd (x, y)`. -/
def lo (x y : Nat) (R : Tape) : Tape :=
  cons false (rep x [true, false] (cons true (cons false (cons true (cons true (rep y [false, true] (cons true R)))))))

/-- The traces of the passed digits, the first (least significant) innermost. -/
def lfo : List (Nat × Nat) → Tape → Tape
  | [], R => R
  | o :: os, R => lfo os (lo o.1 o.2 R)

def lpc (o : Nat × Nat) : Nat := if o.2 = 0 then 2 * o.1 + 6 else 2 * o.1 + 2 * (o.2 - 1) + 8

/-- E passes one digit whose upper neighbour ends in 1. -/
theorem lp (x y : Nat) (L R : Tape) :
    steps (lpc (x, y)) ⟨rep y [false, true] (cons false (rep (x + 2) [false, true] (cons true L))), cons true R, .E⟩
      = some ⟨L, cons true (lo x y R), .E⟩ := by
  cases y with
  | zero => exact lpass0 x L R
  | succ y =>
    have h := lpassS x y L R
    simp only [lpc, Nat.succ_ne_zero y, ite_false, Nat.add_sub_cancel]
    have e : cons false (rep y [true, false] (cons true (cons true R))) = rep (y + 1) [false, true] (cons true R) :=
      rot false true y (cons true R)
    simp only [lo]; rw [← e]; exact h


/-! ## Runs without step counts -/

/-- `c` reaches `c'` in some number of steps. -/
def Reach (c c' : Config) : Prop := ∃ n, steps n c = some c'

theorem Reach.of {n : Nat} {c c' : Config} (h : steps n c = some c') : Reach c c' := ⟨n, h⟩

theorem Reach.refl (c : Config) : Reach c c := ⟨0, rfl⟩

theorem Reach.trans {c c' c'' : Config} (h₁ : Reach c c') (h₂ : Reach c' c'') : Reach c c'' := by
  obtain ⟨a, ha⟩ := h₁; obtain ⟨b, hb⟩ := h₂; exact ⟨a + b, steps_seq H83065.trans ha hb⟩

/-- Reaching a halting configuration. -/
theorem Reach.halts {c c' : Config} (h : Reach c c') (hs : step c' = none) : TM.Halts H83065.trans c := by
  obtain ⟨n, hn⟩ := h; exact ⟨n, c', hn, hs⟩

/-! ## The left chain -/

/-- A passed digit without its last cell. -/
def pdm (o : Nat × Nat) (X : Tape) : Tape := rep o.2 [false, true] (cons false (rep (o.1 + 2) [false, true] X))

theorem iw_pd (o : Nat × Nat) (X : Tape) : iw (pd o) X = cons true (pdm o X) := by
  simp only [pd, iw, pdm]; rw [rot1]

/-- E on the last cell of the least significant passed digit walks to the last cell of the item above them. -/
theorem left_chain (os : List (Nat × Nat)) : ∀ (o : Nat × Nat) (L R : Tape),
    Reach ⟨pdm o (enc (os.map pd).reverse (cons true L)), cons true R, .E⟩ ⟨L, cons true (lfo (o :: os) R), .E⟩ := by
  induction os with
  | nil => intro o L R; exact Reach.of (lp o.1 o.2 L R)
  | cons o' os ih =>
    intro o L R
    have e : enc ((o' :: os).map pd).reverse (cons true L) = cons true (pdm o' (enc (os.map pd).reverse (cons true L))) := by
      simp only [List.map_cons, List.reverse_cons]; rw [enc_snoc, iw_pd]
    rw [e]
    exact (Reach.of (lp o.1 o.2 _ R)).trans (ih o' L (lo o.1 o.2 R))

/-- A sweep starts: from the right end to the last cell of the blocker `blk`, past the digits `os` (least
significant first).  `f` is the blocker without its last cell, a 1. -/
theorem start (P : List It) (blk : It) (f : Tape → Tape) (hf : iwm blk = some f) (os : List (Nat × Nat)) (a b : Nat) :
    Reach (Kc (P ++ [blk] ++ (os.map pd).reverse) (a + 1) (b + 1)) ⟨f (enc P blank), cons true (lfo os (RA a b)), .E⟩ := by
  cases os with
  | nil =>
    simp only [List.map_nil, List.reverse_nil, List.append_nil, Kc]
    rw [enc_snoc, iw_ends1 blk f hf]
    exact Reach.of (chunkA a b _)
  | cons o os =>
    simp only [Kc, List.map_cons, List.reverse_cons, ← List.append_assoc]
    rw [enc_snoc, iw_pd, enc_append, enc_snoc, iw_ends1 blk f hf]
    exact (Reach.of (chunkA a b _)).trans (left_chain os o _ _)

/-! ## The way back -/

/-- What `bpass` leaves left of the head for one passed digit. -/
def bc (o : Nat × Nat) (L : Tape) : Tape :=
  cons false (cons false (cons false (rep o.2 [false, true] (cons true (cons false (rep o.1 [true, false] (cons true L)))))))

def bfold : List (Nat × Nat) → Tape → Tape
  | [], L => L
  | o :: os, L => bc o (bfold os L)

theorem bchain (os : List (Nat × Nat)) : ∀ L R : Tape, Reach ⟨L, lfo os R, .B⟩ ⟨bfold os L, R, .B⟩ := by
  induction os with
  | nil => intro L R; exact Reach.refl _
  | cons o os ih => intro L R; exact (ih L (lo o.1 o.2 R)).trans (Reach.of (bpass o.1 o.2 _ R))

/-- What `cpass` leaves left of the head (besides two cells 0) for one passed digit. -/
def cc (o : Nat × Nat) (L : Tape) : Tape :=
  rep o.2 [true, false] (cons false (cons false (cons false (cons true (rep o.1 [false, true] (cons false (cons true L)))))))

def cfold : List (Nat × Nat) → Tape → Tape
  | [], L => L
  | o :: os, L => cc o (cfold os L)

theorem rot0 (n : Nat) (X : Tape) : rep n [false, true] (cons false X) = cons false (rep n [true, false] X) :=
  rot' false true n X

theorem cchain (os : List (Nat × Nat)) :
    ∀ L R : Tape, Reach ⟨cons false (cons false L), lfo os R, .C⟩ ⟨cons false (cons false (cfold os L)), R, .C⟩ := by
  induction os with
  | nil => intro L R; exact Reach.refl _
  | cons o os ih =>
    intro L R
    refine (ih L (lo o.1 o.2 R)).trans ?_
    have h := cpass o.1 o.2 (cfold os L) R
    rw [rot0] at h
    exact Reach.of h

/-! ## How the way back reads as items -/

/-- A carried digit: `pd (x, y)` becomes `d0 (x + 2) y`. -/
def cd (o : Nat × Nat) : It := .d false (o.1 + 2) o.2

theorem rep2 (n : Nat) (w : List Bool) (X : Tape) : rep (n + 1) w X = rep n w (app w X) := (rep_app_comm n w X).symm

theorem rep_cons2 (n : Nat) (a b : Bool) (X : Tape) : rep n [a, b] (cons a (cons b X)) = rep (n + 1) [a, b] X :=
  rep_app_comm n [a, b] X

theorem cc_eq (o : Nat × Nat) (L : Tape) : cc o L = iw (cd o) L := by
  simp only [cc, cd, iw]
  rw [rep_cons2 o.1 false true]; rfl

theorem cfold_eq (os : List (Nat × Nat)) (L : Tape) : cfold os L = enc (os.map cd).reverse L := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [cfold, List.map_cons, List.reverse_cons]; rw [enc_snoc, ih, cc_eq]

/-- `(10)^y 0 0 0` pushed onto `X`: the open end of an overflow rebuild. -/
def bt (y : Nat) (X : Tape) : Tape := cons false (cons false (cons false (rep y [false, true] X)))

/-- The rebuild shifts each digit's first block down: the passed digits `os` (least significant first), below an
item whose first block is `y0`, become these digits 0, and the last first block is left open. -/
def bsh (y0 : Nat) : List (Nat × Nat) → List It × Nat
  | [] => ([], y0)
  | o :: os => ((bsh y0 os).1 ++ [.d false (bsh y0 os).2 (o.1 + 2)], o.2)

/-- `bsh` in one pass, for compiled code. -/
def bshAcc (y0 : Nat) : List (Nat × Nat) → List It → List It
  | [], acc => acc
  | [o], acc => .d false y0 (o.1 + 2) :: acc
  | o :: o' :: os, acc => bshAcc y0 (o' :: os) (.d false o'.2 (o.1 + 2) :: acc)

def bshFast (y0 : Nat) (os : List (Nat × Nat)) : List It × Nat :=
  (bshAcc y0 os [], match os with | [] => y0 | o :: _ => o.2)

theorem bshAcc_eq (y0 : Nat) (os : List (Nat × Nat)) (acc : List It) : bshAcc y0 os acc = (bsh y0 os).1 ++ acc := by
  fun_induction bshAcc y0 os acc with
  | case1 => simp [bsh]
  | case2 => simp [bsh]
  | case3 o o' os acc ih => rw [ih]; simp [bsh]

@[csimp] theorem bsh_eq_fast : @bsh = @bshFast := by
  funext y0 os
  refine Prod.ext ?_ ?_
  · simp [bshFast, bshAcc_eq]
  · cases os <;> rfl

theorem bc_bt (o : Nat × Nat) (y : Nat) (X : Tape) : bc o (bt y X) = bt o.2 (iw (.d false y (o.1 + 2)) X) := by
  simp only [bc, bt, iw]
  rw [rep_cons2 o.1 true false]; rfl

theorem bfold_eq (y0 : Nat) (os : List (Nat × Nat)) (X : Tape) :
    bfold os (bt y0 X) = bt (bsh y0 os).2 (enc (bsh y0 os).1 X) := by
  induction os with
  | nil => rfl
  | cons o os ih => simp only [bfold, bsh]; rw [ih, bc_bt, enc_snoc]

/-! ## The ends of a sweep -/

theorem RA_eq' (a b : Nat) :
    RA a b = rep (a + 1) [false, true] (cons false (cons true (cons true (rep (b + 3) [false, true] blank))))
  := RA_eq a b

/-- An overflow sweep ends: the open first block `y` and the old `a + 1` make the new last digit. -/
theorem bend' (its : List It) (y a b : Nat) :
    Reach ⟨bt y (enc its blank), RA a b, .B⟩ (Kc (its ++ [.d true (y + 1) (a + 1)]) (b + 4) 1) := by
  rw [RA_eq']
  have h := bend a b (rep y [false, true] (enc its blank))
  refine Reach.of (h.trans ?_)
  simp only [Kc, enc_snoc, iw]
  rw [rep_cons2 a true false, rep_cons2 (b + 2) false true]; rfl

/-- A carry sweep ends: `a` and `b` grow by one and two. -/
theorem cend' (its : List It) (a b : Nat) :
    Reach ⟨cons false (cons false (enc its blank)), RA a b, .C⟩ (Kc its (a + 2) (b + 3)) := by
  rw [RA_eq']
  have h := cend a b (enc its blank)
  refine Reach.of (h.trans ?_)
  simp only [Kc]; rfl

end H83065
