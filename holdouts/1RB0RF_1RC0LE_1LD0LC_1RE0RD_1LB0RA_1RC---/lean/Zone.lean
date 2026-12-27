import Machine

/-!
# 1RB0RF_1RC0LE_1LD0LC_1RE0RD_1LB0RA_1RC---: the settled zone at the right end

Written by hand.  Next to the right end of the tape there is a zone that the head crosses on every visit to that end.
Read from the end inward, it is the header `11100100` followed by a word in the two letters `u = 101100` and
`v = 0101101`.  `zone_visit`: a visit crosses the zone to the end of the tape and back out, or in and out again, in
`102 (|w| + 1)` steps, whatever the word `w`; it puts back the same header and the same word, 3 cells further out.
So the rest of the tape never learns what `w` is (`zone_visits`), no halt happens inside the zone, and whether the
machine halts does not depend on `w` as long as the head comes back out of the rest in the way `Ret` says
(`zone_never_halts`, `zone_halts`).  That the real run keeps doing this is measured, not proved.

The twin 1RB0LE_1LC0RA_1RD0RC_1LA0LD_1LB0LF_1LC--- has the same rules in a mirror.
-/

namespace H112382

open TM

set_option maxRecDepth 20000

/-- A configuration in state C, described from the right end: `outer` is the tape on the right of the head, `inner`
the tape from the head's cell on, going left.  Both list the nearest cell first. -/
def at_ (outer inner : Tape) : Config := ⟨tail inner, cons (inner 0) outer, .C⟩

/-- The header of the zone, from the end inward. -/
def hdr : List Bool := [true, true, true, false, false, true, false, false]

/-- The two letters, as the head leaves them on its way out to the end: `u = 101100` (`false`), `v = 0101101` (`true`). -/
def letIn : Bool → List Bool
  | false => [true, false, true, true, false, false]
  | true => [false, true, false, true, true, false, true]

/-- The zone's word as cells, from the end inward. -/
def zone : List Bool → Tape → Tape
  | [], R => R
  | a :: w, R => app (letIn a) (zone w R)

/-- The two letters as the head leaves them on its way inward, nearest cell first. -/
def letOut : Bool → List Bool
  | false => [false, true, false, true, false, true]
  | true => [false, false, true, false, true, false, true]

/-- The zone's word once the head has crossed it inward, nearest cell first (so the last letter comes first). -/
def crossed : List Bool → Tape → Tape
  | [], X => X
  | a :: w, X => crossed w (app (letOut a) X)

/-- What the head leaves behind on the last 11 cells when it comes out of the zone. -/
def foot : List Bool := [false, false, false, true, false, false, true, false, true, false, true]

/-- The same cells as `letOut`, cut at other places: the form the inward crossing writes. -/
def letOut' : Bool → List Bool
  | false => [true, false, true, false, true, false]
  | true => [true, false, true, false, true, false, false]

def crossed' : List Bool → Tape → Tape
  | [], X => X
  | a :: w, X => crossed' w (app (letOut' a) X)

theorem recut (w : List Bool) (X : Tape) :
    crossed' w (app [true, false, true, false, true] X) = app [true, false, true, false, true] (crossed w X) := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih => cases a <;> exact ih _

/-- Turning at the end of the tape: the head goes through the header and comes out on its inner side. -/
theorem turn (X R : Tape) :
    steps 102 (at_ (app [false, false, false] X) (app hdr R)) =
      some (at_ (app [false, false, false, true, false, false] (app [true, false, true, false, true] X)) R) := rfl

/-- The inward crossing of a word. -/
theorem inward (w : List Bool) (X R : Tape) : ∃ n, n + 71 * w.count true + 18 * w.count false = 102 * w.length ∧
    steps n (at_ (app [false, false, false, true, false, false] X) (zone w R)) = some (at_ (app [false, false, false, true, false, false] (crossed' w X)) R) := by
  induction w generalizing X with
  | nil => exact ⟨0, rfl, rfl⟩
  | cons a w ih =>
    obtain ⟨n, hn, h⟩ := ih (app (letOut' a) X)
    cases a
    · refine ⟨84 + n, by simp; omega, steps_seq trans (a := 84) ?_ h⟩
      rfl
    · refine ⟨31 + n, by simp; omega, steps_seq trans (a := 31) ?_ h⟩
      rfl

/-- The outward crossing of a word: the header moves out through it. -/
theorem outward (w : List Bool) (X R : Tape) :
    steps (71 * w.count true + 18 * w.count false) (at_ (crossed w X) (app hdr R)) =
      some (at_ X (app hdr (zone w R))) := by
  induction w generalizing X with
  | nil => rfl
  | cons a w ih =>
    have h := ih (app (letOut a) X)
    cases a
    · have h1 : steps 18 (at_ (app (letOut false) X) (app hdr (zone w R))) =
          some (at_ X (app hdr (zone (false :: w) R))) := rfl
      exact steps_congr trans (by simp; omega) (steps_seq trans h h1)
    · have h1 : steps 71 (at_ (app (letOut true) X) (app hdr (zone w R))) =
          some (at_ X (app hdr (zone (true :: w) R))) := rfl
      exact steps_congr trans (by simp; omega) (steps_seq trans h h1)

/-- The machine at the right end of its tape, with the zone word `w` and then the rest `R`. -/
def atEnd (w : List Bool) (R : Tape) : Config := at_ blank (app hdr (zone w R))

/-- In `n` steps the head goes from the zone into the rest `R` and comes back to the zone, leaving `R'`, and does not
look past the last 11 cells of the zone (`X` is arbitrary). -/
def Ret (n : Nat) (R R' : Tape) : Prop :=
  ∀ X : Tape, steps n (at_ (app foot X) R) = some (at_ X (app hdr R'))

/-- From the end of the tape to the inner edge of the zone. -/
theorem leave (w : List Bool) (R : Tape) :
    ∃ n, n + 71 * w.count true + 18 * w.count false = 102 * (w.length + 1) ∧
      steps n (atEnd w R) = some (at_ (app foot (crossed w blank)) R) := by
  have hb : app [false, false, false] blank = blank := by simp [cons_false_blank]
  have h1 := turn blank (zone w R)
  rw [hb] at h1
  obtain ⟨n, hn, h2⟩ := inward w (app [true, false, true, false, true] blank) R
  rw [recut] at h2
  exact ⟨102 + n, by omega, steps_seq trans h1 h2⟩

/-- **One visit.**  If the head comes back from the rest after `n` steps, then `n + 102 (|w| + 1)` steps lead from the
end of the tape to the (new) end of the tape, with the same zone word, for every word `w`. -/
theorem zone_visit {n : Nat} {R R' : Tape} (h : Ret n R R') (w : List Bool) :
    steps (n + 102 * (w.length + 1)) (atEnd w R) = some (atEnd w R') := by
  obtain ⟨k, hk, h1⟩ := leave w R
  exact steps_congr trans (by omega) (steps_seq trans (steps_seq trans h1 (h _)) (outward w blank R'))

/-- `k` visits in a row leave the zone word as it is. -/
theorem zone_visits (R : Nat → Tape) (t : Nat → Nat) (k : Nat) (h : ∀ i, i < k → Ret (t i) (R i) (R (i + 1)))
    (w : List Bool) : ∃ n, k ≤ n ∧ steps n (atEnd w (R 0)) = some (atEnd w (R k)) := by
  induction k with
  | zero => exact ⟨0, Nat.le_refl _, rfl⟩
  | succ k ih =>
    obtain ⟨n, hn, h1⟩ := ih (fun i hi => h i (by omega))
    exact ⟨_, by omega, steps_seq trans h1 (zone_visit (h k (by omega)) w)⟩

/-- If the rest always sends the head back, the machine never halts, whatever the zone holds. -/
theorem zone_never_halts (R : Nat → Tape) (t : Nat → Nat) (h : ∀ i, Ret (t i) (R i) (R (i + 1))) (w : List Bool) :
    ¬ Halts trans (atEnd w (R 0)) :=
  not_halts_of_forall trans (forall_of_unbounded trans (fun m => ∃ c, steps m (atEnd w (R 0)) = some c)
    (fun k => by
      obtain ⟨n, hn, e⟩ := zone_visits R t k (fun i _ => h i) w
      exact ⟨n, hn, _, e⟩)
    (fun _ hm => hm))

/-- If the rest halts without looking past the last 11 cells of the zone, the machine halts, whatever the zone holds. -/
theorem zone_halts {R : Tape} (h : ∀ X, Halts trans (at_ (app foot X) R)) (w : List Bool) :
    Halts trans (atEnd w R) := by
  obtain ⟨k, _, h1⟩ := leave w R
  obtain ⟨n, c, h2, hc⟩ := h (crossed w blank)
  exact ⟨k + n, c, steps_seq trans h1 h2, hc⟩

end H112382
