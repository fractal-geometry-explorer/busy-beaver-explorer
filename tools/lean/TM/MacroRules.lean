import TM.Basic

/-!
# Rules of the run-length macro simulator `rleaccel_rec.py`, as theorems

`tools/py/bbtools/rleaccel_lean.py` writes one theorem per rule that `rleaccel_rec.py` proves: the symbolic replay of
one cycle becomes a chain of `rfl` segments (macro steps), crossings (`cross_r`, `cross_ml`) and applications of
earlier rules, and the rule applied `k` times is proved by induction on `k`.  This file has the few lemmas those
proofs share.

The macro simulator keeps the head at the edge of a block.  Moving right, the head is on the first cell of the
block ahead, an ordinary `Cfg`.  Moving left, it is on the last cell of the block ahead (on its left), which is
`lcfg l r q`: `l` is the left tape including the cell under the head.
-/

namespace TM

variable {Q : Type} (δ : Q → Bool → Option (Bool × Dir × Q))

/-- The head on the first cell of `l` (the left tape, nearest cell first), `r` the tape to its right. -/
def lcfg (l r : Tape) (q : Q) : Cfg Q := ⟨tail l, cons (l 0) r, q⟩

/-- Crossing to the left in the `lcfg` form: one pass over `w` (with `u` travelling on the right) crosses `w^k`. -/
theorem cross_ml {s : Nat} {q : Q} {u w v : List Bool}
    (h : ∀ L R : Tape, steps δ s (lcfg (app w L) (app u R) q) = some (lcfg L (app u (app v R)) q)) (k : Nat) :
    ∀ L R : Tape, steps δ (k * s) (lcfg (rep k w L) (app u R) q) = some (lcfg L (app u (rep k v R)) q) := by
  induction k with
  | zero => intro L R; simp
  | succ k ih =>
    intro L R
    have e : (k + 1) * s = s + k * s := by rw [Nat.succ_mul, Nat.add_comm]
    rw [e]
    have h₂ := ih L (app v R)
    rw [rep_app_comm] at h₂
    exact steps_seq δ (h (rep k w L) R) h₂

/-- Restating a run with equal step count and configurations. -/
theorem steps_bridge {a b : Nat} {c c' d d' : Cfg Q} (h : steps δ a c = some d) (hab : a = b) (hc : c = c')
    (hd : d = d') : steps δ b c' = some d' := by
  subst hab hc hd; exact h

/-- Blank cells in front of blank tape are blank tape. -/
theorem app_zeros_blank (w : List Bool) (hw : w.all (· == false) = true) : app w blank = blank := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hw
    rw [app_cons, ih hw.2, hw.1, cons_false_blank]

theorem rep_allzero_blank (n : Nat) (w : List Bool) (hw : w.all (· == false) = true) : rep n w blank = blank := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ, ih, app_zeros_blank w hw]

end TM
