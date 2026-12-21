import VisitCheck

/-!
# The checker in segments

`check (a + b) s` can be evaluated in two parts (`check_add`), and the word in between can be written down as a
number (`dec len n`: the `len` low bits of `n`, lowest first).  So a long run is a chain of short evaluations.
-/

namespace VisitLaw

/-- The `len` low bits of `n`, lowest first. -/
def dec (len n : Nat) : List Bool :=
  go len []
where
  go : Nat → List Bool → List Bool
    | 0, acc => acc
    | i + 1, acc => go i (n.testBit i :: acc)

/-- The number whose bits are the word, lowest first. -/
def enc (s : List Bool) : Nat :=
  go s.reverse 0
where
  go : List Bool → Nat → Nat
    | [], a => a
    | b :: t, a => go t (2 * a + (if b then 1 else 0))

/-- `k` rounds take the word `dec la a` to the word `dec lb b`. -/
def seg (k la a lb b : Nat) : Bool :=
  match iter k (dec la a) with
  | some s => s == dec lb b
  | none => false

theorem seg_sound {k la a lb b : Nat} (h : seg k la a lb b = true) : iter k (dec la a) = some (dec lb b) := by
  unfold seg at h
  split at h
  · rename_i s hs
    rw [hs, eq_of_beq h]
  · cases h

theorem iter_add {a b : Nat} {s t : List Bool} (h : iter a s = some t) : iter (b + a) s = iter b t := by
  induction a generalizing s with
  | zero => cases h; rfl
  | succ a ih =>
    unfold iter at h
    split at h
    · rename_i s' hs
      have e : iter (b + a + 1) s = iter (b + a) s' := by
        show (match round s with | some s' => iter (b + a) s' | none => none) = _
        rw [hs]
      exact e.trans (ih h)
    · cases h

theorem check_add {a b : Nat} {s t : List Bool} (h : iter a s = some t) : check (b + a) s = check b t := by
  unfold check
  rw [iter_add h]

end VisitLaw
