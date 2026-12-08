import FF
import Step

/-!
# Accelerated events and runs

`evstep` is `py/abs/fastabs.py`'s `fstep`: the plain carries up to the next special sweep in closed form (`ff`, with
`K` from `counter.next_special`, here `nextK`), then the special sweep (`astep`).  It returns `none` where Python
raises or a hypothesis fails; `ffOK` is checked, so `nextK` needs no proof.  `frun n` is `n` events.

`evstep_sound`, `frun_sound`: the machine goes from the configuration before to the one after.
-/

namespace H83065

open TM

def digOf : It → Option Dig
  | .d k u v => some (k, u, v)
  | _ => none

/-- Split a list given least significant first into its leading digits and the rest. -/
def splD : List It → List Dig × List It
  | [] => ([], [])
  | x :: xs =>
    match digOf x with
    | some d => (d :: (splD xs).1, (splD xs).2)
    | none => ([], x :: xs)

theorem splD_eq (r : List It) : r = ((splD r).1.map dg) ++ (splD r).2 := by
  induction r with
  | nil => rfl
  | cons x xs ih =>
    simp only [splD]
    cases h : digOf x with
    | none => rfl
    | some d =>
      simp only [List.map_cons, List.cons_append]; rw [← ih]
      cases x <;> simp [digOf] at h; subst h; rfl

/-- `its = top ++ seg ds` with `ds` the bottom run of digits. -/
def bottom (its : List It) : List It × List Dig := ((splD its.reverse).2.reverse, (splD its.reverse).1)

theorem bottom_eq (its : List It) : its = (bottom its).1 ++ seg (bottom its).2 := by
  have h := congrArg List.reverse (splD_eq its.reverse)
  rw [List.reverse_reverse, List.reverse_append] at h
  simpa [bottom, seg] using h

/-- `counter.next_special` minus one: the number of plain carries before the next special sweep. -/
def nextK (ds : List Dig) : Nat :=
  let X := (ds.zipIdx.map fun (d, i) => d.1.toNat * 2 ^ i).sum
  let cands := ds.zipIdx.map fun ((k, u, v), i) =>
    let p := 2 ^ i
    let f := p - X % p
    let m := min (v - 1) (min (if k && u < 2 then 0 else v - 1) (if !k && u == 0 then 1 else v - 1))
    f + m * p
  (cands.foldl min (2 ^ ds.length - X)) - 1

/-- One accelerated event. -/
def evstep (its : List It) (a b : Nat) : Option Res :=
  let (top, ds) := bottom its
  let K := nextK ds
  if K = 0 then astep its a b
  else
    match a, b with
    | a1 + 1, b1 + 1 =>
      if ffOK ds K then astep (top ++ seg (ff ds K)) (a1 + 1 + K) (b1 + 1 + 2 * K) else none
    | _, _ => none

theorem evstep_sound (its : List It) (a b : Nat) (r : Res) (h : evstep its a b = some r) :
    Reach (Kc its a b) (Kc r.1 r.2.1 r.2.2) := by
  unfold evstep at h
  simp only at h
  split at h
  · exact astep_sound _ _ _ _ h
  · match a, b, h with
    | a1 + 1, b1 + 1, h =>
      simp only at h
      split at h
      · rename_i hok
        have e := bottom_eq its
        refine Reach.trans ?_ (astep_sound _ _ _ _ h)
        conv => lhs; rw [e]
        exact ff_reach _ _ _ a1 b1 hok
      · simp at h

/-- `n` accelerated events. -/
def frun : Nat → List It → Nat → Nat → Option Res
  | 0, its, a, b => some (its, a, b)
  | n + 1, its, a, b =>
    match evstep its a b with
    | none => none
    | some r => frun n r.1 r.2.1 r.2.2

theorem frun_sound (n : Nat) (its : List It) (a b : Nat) (r : Res) (h : frun n its a b = some r) :
    Reach (Kc its a b) (Kc r.1 r.2.1 r.2.2) := by
  induction n generalizing its a b with
  | zero => simp [frun] at h; subst h; exact Reach.refl _
  | succ n ih =>
    simp only [frun] at h
    split at h
    · simp at h
    · rename_i r1 h1
      exact (evstep_sound _ _ _ _ h1).trans (ih _ _ _ h)

end H83065
